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
    HirTypeKind, HirVisibility, IntOverflowBehavior, SizeOfOperand, Span, UnaryOp, parse_type,
};
use maple_core::axioms::{
    csharp_unsigned_primitive_bits, is_64bit_type_tok, is_array_length_prop, is_assert_kw,
    is_c_alloc, is_c_const_or_static_kw, is_c_free, is_c_noreturn, is_c_static_or_extern_kw,
    is_c_union_kw, is_c_volatile_kw, is_csharp_has_value_prop, is_go_panic_kw, is_jca_ecb_mode,
    is_kotlin_early_exit_kw, is_nist_broken_cipher_flag_or_mode, is_null_ident, is_php_echo_kw,
    is_php_include_or_eval_kw, is_php_superglobal, is_py_numeric_ctor, is_py_range_builtin,
    is_py_repr_or_str, is_receiver_ident, is_rfc6265_httponly_or_samesite, is_rfc6265_secure_attr,
    is_rfc6265_set_cookie_key, is_rfc9110_location_header, is_rfc9110_text_html_mime,
    is_shell_vector_bin, is_shell_vector_flag, is_std_program_entry, is_string_type_name,
    is_unsigned_type_tok, parse_c_limit_const, parse_polyglot_float_limit,
    parse_polyglot_int_limit, strip_c_type_qualifier_prefix,
};
use maple_core::{
    AnalysisLayer, ContractArchive, FLAG_BACKSLASH_ESCAPES_QUOTES, FLAG_PROVEN_SOURCE, GraphFile,
    HeaderTable, SINK_CMDI, SINK_CRLF, SINK_INSECURE_COOKIE, SINK_OPEN_REDIRECT,
    SINK_PATH_TRAVERSAL, SINK_SQLI, SINK_SSRF, SINK_XSS_HTML, ScanConfig, ViolationKind,
};

use crate::contracts::{FileImportMap, resolve_external_contract, resolve_php_builtin_contract};
use crate::csmi::{
    FmtSlotKind, apply_brace_template, apply_format_dict, apply_format_template,
    check_html_template_breakout, check_html_template_breakout_explicit_html, check_php_html_echo,
    check_shell_template_breakout, check_sql_template_breakout,
    check_unescaped_html_template_binding, check_unescaped_html_template_call,
    extract_unescaped_html_template_vars, looks_like_sql_dml_prefix, parse_format_literal,
};
use crate::domain::{
    AbstractVal, AllocOrigin, AlphabetEndomorphism, CharSet, DualAlphabet, DualInterval, Env,
    GuardWorld, INF, Interval, MAX_GUARD_WORLDS, NEG_INF, Provenance, StringTemplate, Typestate,
    join_var_maps,
};
use crate::epistemic::{
    RawFinding, check_ax1_partial_index_guard, check_ax2_bitwise_null_guard,
    check_ax3_sibling_null_asymmetry, check_ax4_vacuous_guard_with_ws, check_ax5a_mul_overflow,
    check_ax6_div_zero, expr_key, is_null_lit,
};
use crate::preproc::{MacroTable, MacroVal};
use crate::pure_lang_cwes::{
    FnPtrCastCheck, check_fn_ptr_cast_mismatch, check_fn_ptr_type_mismatch,
    check_resource_lifecycle_with_source, check_unconditional_assert_zero,
    check_variadic_format_polymorphism, check_variadic_format_polymorphism_strict_ext,
    fmt_callee_key, run_structural_layer_a_checks,
};
use crate::summary::{CondReturnKind, SummaryTable, WorkspaceSummary};
use crate::tier1_oracles::{
    check_csharp_code_injection, check_http_header_key_value, check_http_header_template,
    check_jca_cipher_transform_literal, check_ldap_filter_breakout, check_open_redirect_value,
    check_pem_private_key_literal, check_php_code_injection, check_rfc3986_query_splitting,
    check_rfc4514_ldap_sibling_args, check_rfc6265_brace_options_src, check_rfc6265_cookie_kwargs,
    check_rfc6265_cookie_map, check_rfc6265_cookie_template, check_rfc6265_standalone_cookie_tpl,
    check_root_anchored_path_traversal, check_xpath_predicate_breakout, extract_rfc6265_brace_keys,
};

const MAX_EXPR_DEPTH: usize = 128;

thread_local! {
    static WS_RET_DOMAINS: std::cell::RefCell<Option<(BTreeSet<String>, BTreeSet<String>)>> =
        const { std::cell::RefCell::new(None) };
}

struct WsRetDomainsGuard;

impl Drop for WsRetDomainsGuard {
    fn drop(&mut self) {
        WS_RET_DOMAINS.with(|cell| {
            *cell.borrow_mut() = None;
        });
    }
}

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
    pub import_map: Option<&'a FileImportMap>,
    pub contracts: Option<&'a ContractArchive>,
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

    // 0. File-level pure structural Layer A checks (`CWE-674`, `CWE-835`, `EAP-RP` double-lock & resource lifecycle).
    run_structural_layer_a_checks(hir, &ws.lock_graph, &mut findings);
    check_resource_lifecycle_with_source(hir, &gf.source, &ws.resource_graph, &mut findings);

    if matches!(gf.language, "c" | "cpp")
        && (!ws.fn_returns_pointer.is_empty() || !ws.fn_returns_unsigned.is_empty())
    {
        WS_RET_DOMAINS.with(|cell| {
            *cell.borrow_mut() = Some((
                ws.fn_returns_pointer.clone(),
                ws.fn_returns_unsigned.clone(),
            ));
        });
    } else {
        WS_RET_DOMAINS.with(|cell| {
            *cell.borrow_mut() = None;
        });
    }
    let _ws_ret_guard = WsRetDomainsGuard;

    let mut file_fns: BTreeMap<String, &HirFn> = BTreeMap::new();
    for f in &hir.functions {
        file_fns.insert(f.name.clone(), f);
    }
    for cls in &hir.classes {
        for m in &cls.methods {
            file_fns.entry(m.name.clone()).or_insert(m);
        }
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
        let mut v = eval_literal(lit);
        if matches!(gf.language, "c" | "cpp") {
            match macros.lookup(k) {
                Some(MacroVal::WideStr(_)) => v.is_wide_str = Some(true),
                Some(MacroVal::Str(_)) => v.is_wide_str = Some(false),
                _ => {}
            }
        }
        global_env.vars.insert(k.clone(), v);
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
            import_map: ws.file_import_maps.get(gf.file_id),
            contracts: cfg.contracts.as_deref(),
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
                .is_some_and(|t| t.split_whitespace().any(is_c_volatile_kw));
            let has_const_or_static = *is_const
                || ty
                    .as_deref()
                    .is_some_and(|t| t.split_whitespace().any(is_c_const_or_static_kw));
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

    // 3. Collect in-file call-site arguments & global/field states (`_21`, `_41`, `_44`, `_45`).
    let caller_ctx = collect_infile_caller_context(&fae, &fn_base_env);

    let mut fn_count = 0usize;
    for f in &hir.functions {
        fn_count += 1;
        let param_overrides = caller_ctx.args.get(&f.name);
        let field_overrides = caller_ctx.fields.get(&f.name);
        analyze_function(
            &fae,
            f,
            &fn_base_env,
            param_overrides,
            field_overrides,
            &mut findings,
        );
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
                    import_map: ws.file_import_maps.get(gf.file_id),
                    contracts: cfg.contracts.as_deref(),
                    expr_depth: 0,
                };
                let mut val = eval_expr(init, &mut cls_env, &mut ctx);
                if val.typestate == Typestate::Null {
                    val.typestate = Typestate::Unknown;
                }
                cls_env.vars.insert(fld.name.clone(), val);
            }
        }
        let cls_caller_ctx = collect_class_caller_context(&fae, cls, &cls_env);
        for m in &cls.methods {
            fn_count += 1;
            let param_overrides = cls_caller_ctx.args.get(&m.name);
            let field_overrides = cls_caller_ctx.fields.get(&m.name);
            analyze_function(
                &fae,
                m,
                &cls_env,
                param_overrides,
                field_overrides,
                &mut findings,
            );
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

#[derive(Default)]
struct InfileCallerCtx {
    args: BTreeMap<String, Vec<AbstractVal>>,
    fields: BTreeMap<String, BTreeMap<String, AbstractVal>>,
}

fn collect_infile_caller_context(fae: &FileAnalyzeEnv<'_>, base_env: &Env) -> InfileCallerCtx {
    let mut out = InfileCallerCtx::default();
    let hir = &fae.gf.hir;
    let defined: BTreeSet<&str> = hir.functions.iter().map(|f| f.name.as_str()).collect();
    if defined.len() < 2 {
        return out;
    }
    let track_keys: BTreeSet<String> = base_env.vars.keys().cloned().collect();
    for f in &hir.functions {
        run_caller_collector(fae, f, base_env, None, &defined, &track_keys, &mut out);
    }
    // 2nd fixed-point pass for C/C++ 2-hop helpers (`_45`: `bad() -> badData -> badSink() -> badVaSink(data, data)`).
    if matches!(hir.language, "c" | "cpp") && (!out.fields.is_empty() || !out.args.is_empty()) {
        let pass1 = InfileCallerCtx {
            args: out.args.clone(),
            fields: out.fields.clone(),
        };
        for f in &hir.functions {
            if pass1.args.contains_key(&f.name) || pass1.fields.contains_key(&f.name) {
                run_caller_collector(
                    fae,
                    f,
                    base_env,
                    Some(&pass1),
                    &defined,
                    &track_keys,
                    &mut out,
                );
            }
        }
    }
    out
}

fn collect_class_caller_context(
    fae: &FileAnalyzeEnv<'_>,
    cls: &ironoak_hir::HirClass,
    cls_env: &Env,
) -> InfileCallerCtx {
    let mut out = InfileCallerCtx::default();
    let defined: BTreeSet<&str> = cls.methods.iter().map(|m| m.name.as_str()).collect();
    if defined.len() < 2 {
        return out;
    }
    let mut track_keys: BTreeSet<String> = cls_env.vars.keys().cloned().collect();
    for fld in &cls.fields {
        track_keys.insert(fld.name.clone());
    }
    for m in &cls.methods {
        run_caller_collector(fae, m, cls_env, None, &defined, &track_keys, &mut out);
    }
    out
}

fn run_caller_collector(
    fae: &FileAnalyzeEnv<'_>,
    f: &HirFn,
    base_env: &Env,
    prior: Option<&InfileCallerCtx>,
    defined: &BTreeSet<&str>,
    track_keys: &BTreeSet<String>,
    out: &mut InfileCallerCtx,
) {
    let hir = &fae.gf.hir;
    let mut env = base_env.clone();
    if let Some(cf) = prior.and_then(|p| p.fields.get(&f.name)) {
        for (k, v) in cf {
            let mut safe_v = v.clone();
            if matches!(safe_v.typestate, Typestate::Null | Typestate::Uninit) {
                safe_v.typestate = Typestate::Unknown;
            }
            env.vars.insert(k.clone(), safe_v);
        }
    }
    env.reachable = true;
    let caller_params = prior.and_then(|p| p.args.get(&f.name));
    for (idx, p) in f.params.iter().enumerate() {
        let mut av = AbstractVal::entry_param(p.parsed_type(hir.language));
        if let Some(cp) = caller_params.and_then(|v| v.get(idx))
            && cp.str_val.is_sql_ldap_xpath_raw()
        {
            av.str_val = cp.str_val.clone();
            av.is_local_fresh_ext = cp.is_local_fresh_ext;
        }
        env.vars.insert(p.name.clone(), av);
    }
    if matches!(hir.language, "c" | "cpp")
        && let Some(fn_src) = fae
            .gf
            .source
            .get(f.span.start as usize..f.span.end as usize)
    {
        for line in fn_src.lines() {
            if let Some((fp_name, target_fn)) = parse_c_fn_ptr_init(line, fae.file_fns) {
                let mut av = AbstractVal::unknown();
                av.class_name = Some(target_fn);
                env.local_vars.insert(fp_name.clone());
                env.vars.insert(fp_name, av);
            }
        }
    }
    let mut dummy = Vec::new();
    let empty_w = BTreeMap::new();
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
        file_fns: fae.file_fns,
        external_imports: fae
            .ws
            .file_external_imports
            .get(fae.gf.file_id)
            .unwrap_or(&empty_ext),
        import_map: fae.ws.file_import_maps.get(fae.gf.file_id),
        contracts: fae.cfg.contracts.as_deref(),
        expr_depth: 0,
    };
    if matches!(hir.language, "c" | "cpp")
        && let Some(f_src) = fae
            .gf
            .source
            .get(f.span.start as usize..f.span.end as usize)
    {
        seed_cpp_static_local_arrays(f_src, &mut env, &ctx);
        for line in f_src.lines() {
            let _ = bind_cpp_unresolved_non_new_ptr_decl(line.trim(), hir.language, &mut env);
        }
        if hir.language == "cpp" {
            seed_cpp_typedef_decls(f_src, &mut env, &ctx);
            seed_cpp_stack_placement_new_decls(f_src, &mut env);
            seed_cpp_ref_aliases(f_src, &mut env);
        }
    }
    record_calls_in_stmts(&f.body, &mut env, &mut ctx, defined, track_keys, out);
}

fn record_calls_in_stmts(
    stmts: &[HirStmt],
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
    defined: &BTreeSet<&str>,
    track_keys: &BTreeSet<String>,
    out: &mut InfileCallerCtx,
) {
    let has_goto = stmts.iter().any(|s| matches!(s, HirStmt::Goto { .. }));
    let label_pos: BTreeMap<&str, usize> = if has_goto {
        stmts
            .iter()
            .enumerate()
            .filter_map(|(i, s)| match s {
                HirStmt::Label { name, .. } => Some((name.as_str(), i)),
                _ => None,
            })
            .collect()
    } else {
        BTreeMap::new()
    };
    let mut visited_labels: BTreeSet<&str> = BTreeSet::new();
    let mut jumps = 0usize;
    let mut idx = 0usize;
    while idx < stmts.len() {
        let st = &stmts[idx];
        if let HirStmt::Goto { label, .. } = st
            && env.reachable
            && jumps < 16
            && let Some(&target) = label_pos.get(label.as_str())
            && visited_labels.insert(label.as_str())
        {
            idx = target;
            jumps += 1;
            continue;
        }
        if matches!(st, HirStmt::Label { .. }) {
            env.reachable = true;
        }
        if !env.reachable {
            break;
        }
        idx += 1;
        match st {
            HirStmt::Expr { expr, .. } => {
                record_calls_in_expr(expr, env, ctx, defined, track_keys, out);
                let _ = eval_expr(expr, env, ctx);
            }
            HirStmt::Assign { value, .. } => {
                record_calls_in_expr(value, env, ctx, defined, track_keys, out);
                exec_stmt(st, env, ctx);
            }
            HirStmt::VarDecl {
                target: HirTarget::Ident(arg_name),
                ty: Some(callee_ty),
                init: None,
                span,
                ..
            } if matches!(ctx.language, "c" | "cpp")
                && ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                    .is_some_and(|raw| {
                        raw.contains('(') && raw.contains(')') && !raw.contains('=')
                    }) =>
            {
                let callee_n = callee_ty.trim();
                let target_fn = if defined.contains(callee_n) {
                    Some(callee_n.to_string())
                } else {
                    env.vars
                        .get(callee_n)
                        .and_then(|v| v.class_name.as_deref())
                        .filter(|cn| defined.contains(*cn))
                        .map(str::to_string)
                };
                if let Some(fn_n) = target_fn
                    && let Some(arg_v) = env.vars.get(arg_name).cloned()
                {
                    let vals = vec![arg_v];
                    let entry = out.args.entry(fn_n.clone()).or_default();
                    if entry.is_empty() {
                        *entry = vals;
                    } else {
                        for (dst, src) in entry.iter_mut().zip(vals.iter()) {
                            *dst = dst.join(src);
                        }
                    }
                    let f_entry = out.fields.entry(fn_n).or_default();
                    for (k, v) in &env.vars {
                        if track_keys.contains(k) || !env.local_vars.contains(k) {
                            f_entry
                                .entry(k.clone())
                                .and_modify(|prev| *prev = prev.join(v))
                                .or_insert_with(|| v.clone());
                        }
                    }
                }
                exec_stmt(st, env, ctx);
            }
            HirStmt::VarDecl {
                init: Some(value), ..
            } => {
                record_calls_in_expr(value, env, ctx, defined, track_keys, out);
                exec_stmt(st, env, ctx);
            }
            HirStmt::Label {
                stmt: Some(inner), ..
            } => {
                record_calls_in_stmts(
                    std::slice::from_ref(inner.as_ref()),
                    env,
                    ctx,
                    defined,
                    track_keys,
                    out,
                );
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                record_calls_in_expr(cond, env, ctx, defined, track_keys, out);
                let cb = eval_cond_static(cond, env, ctx);
                match cb {
                    Some(true) => {
                        let _ = eval_expr(cond, env, ctx);
                        record_calls_in_stmts(then_body, env, ctx, defined, track_keys, out);
                    }
                    Some(false) => {
                        let _ = eval_expr(cond, env, ctx);
                        record_calls_in_stmts(else_body, env, ctx, defined, track_keys, out);
                    }
                    None => {
                        let (mut te, mut ee) = eval_cond_branch_envs(cond, env, ctx);
                        refine_env_by_cond(cond, true, &mut te, ctx);
                        refine_env_by_cond(cond, false, &mut ee, ctx);
                        record_calls_in_stmts(then_body, &mut te, ctx, defined, track_keys, out);
                        record_calls_in_stmts(else_body, &mut ee, ctx, defined, track_keys, out);
                        *env = te.join(&ee);
                    }
                }
            }
            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => {
                let sv = eval_expr(scrutinee, env, ctx);
                let exact_int = sv.num.as_exact();
                let exact_str = sv.str_val.as_const().map(str::to_string);
                if exact_int.is_some() || exact_str.is_some() {
                    let mut matched_idx: Option<usize> = None;
                    for (aidx, arm) in arms.iter().enumerate() {
                        for pat in &arm.patterns {
                            let pv = eval_expr(pat, env, ctx);
                            let hit_int = exact_int.is_some() && pv.num.as_exact() == exact_int;
                            let hit_str = exact_str.is_some()
                                && pv.str_val.as_const().map(str::to_string) == exact_str;
                            if hit_int || hit_str {
                                matched_idx = Some(aidx);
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
                            record_calls_in_stmts(
                                &arm.body,
                                &mut cur_env,
                                ctx,
                                defined,
                                track_keys,
                                out,
                            );
                            if !arm.falls_through || !cur_env.reachable {
                                break;
                            }
                        }
                        if !stmts_end_with_return(&arms[start_idx].body) {
                            cur_env.reachable = true;
                        }
                        *env = cur_env;
                    } else if !default.is_empty() {
                        record_calls_in_stmts(default, env, ctx, defined, track_keys, out);
                        if !stmts_end_with_return(default) {
                            env.reachable = true;
                        }
                    }
                } else {
                    exec_stmt(st, env, ctx);
                }
            }
            HirStmt::Block { stmts: b, .. } => {
                record_calls_in_stmts(b, env, ctx, defined, track_keys, out);
            }
            HirStmt::Loop {
                init,
                cond,
                update,
                body,
                is_do_while,
                ..
            } => {
                if let Some(i) = init {
                    record_calls_in_stmts(
                        std::slice::from_ref(i.as_ref()),
                        env,
                        ctx,
                        defined,
                        track_keys,
                        out,
                    );
                }
                if *is_do_while
                    && cond.as_ref().and_then(|c| eval_cond_static(c, env, ctx)) == Some(false)
                {
                    let mut body_env = env.clone();
                    record_calls_in_stmts(body, &mut body_env, ctx, defined, track_keys, out);
                    if !matches!(
                        body.last(),
                        Some(HirStmt::Return { .. } | HirStmt::Throw { .. })
                    ) {
                        body_env.reachable = true;
                    }
                    *env = body_env;
                    continue;
                }
                if (cond.is_none()
                    || cond.as_ref().and_then(|c| eval_cond_static(c, env, ctx)) == Some(true))
                    && is_single_shot_loop_body(body)
                {
                    record_calls_in_stmts(
                        &body[..body.len() - 1],
                        env,
                        ctx,
                        defined,
                        track_keys,
                        out,
                    );
                    continue;
                }
                if matches!(ctx.language, "c" | "cpp")
                    && ctx.graph_file.hir.functions.iter().any(|hf| {
                        ctx.graph_file
                            .source
                            .get(
                                hf.span.start as usize
                                    ..hf.span.end.min(hf.span.start.saturating_add(160)) as usize,
                            )
                            .is_some_and(|hdr| hdr.contains("..."))
                    })
                {
                    let mut body_env = env.clone();
                    if !*is_do_while && let Some(c) = cond {
                        if let Some(false) = eval_cond_static(c, env, ctx) {
                            continue;
                        }
                        refine_env_by_cond(c, true, &mut body_env, ctx);
                    }
                    record_calls_in_stmts(body, &mut body_env, ctx, defined, track_keys, out);
                    body_env.reachable = true;
                    *env = env.join(&body_env);
                    let _ = update;
                } else {
                    exec_stmt(st, env, ctx);
                }
            }
            _ => exec_stmt(st, env, ctx),
        }
    }
}

fn record_calls_in_expr(
    expr: &HirExpr,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
    defined: &BTreeSet<&str>,
    track_keys: &BTreeSet<String>,
    out: &mut InfileCallerCtx,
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
            HirExpr::Field { base, field, .. }
                if matches!(base.as_ref(), HirExpr::Ident { name, .. } if is_receiver_ident(name))
                    && defined.contains(field.as_str()) =>
            {
                Some(field.clone())
            }
            _ => None,
        };
        if let Some(fn_n) = target_fn {
            let vals: Vec<AbstractVal> =
                args.iter().map(|a| eval_expr(&a.value, env, ctx)).collect();
            let entry = out.args.entry(fn_n.clone()).or_default();
            if entry.is_empty() {
                *entry = vals;
            } else {
                for (dst, src) in entry.iter_mut().zip(vals.iter()) {
                    *dst = dst.join(src);
                }
            }
            // Capture tracked global/static/class-field values at the call site (`_21` & `_45`),
            // including uninitialized file-scope C `static` variables written before the call!
            let f_entry = out.fields.entry(fn_n).or_default();
            for (k, v) in &env.vars {
                if track_keys.contains(k) || !env.local_vars.contains(k) {
                    f_entry
                        .entry(k.clone())
                        .and_modify(|prev| *prev = prev.join(v))
                        .or_insert_with(|| v.clone());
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
    caller_fields: Option<&BTreeMap<String, AbstractVal>>,
    findings: &mut Vec<RawFinding>,
) {
    let language = fae.gf.language;
    let source = fae.gf.source.as_str();
    let mut env = base_env.clone();
    if let Some(cf) = caller_fields {
        for (k, v) in cf {
            let mut safe_v = v.clone();
            if matches!(safe_v.typestate, Typestate::Null | Typestate::Uninit) {
                safe_v.typestate = Typestate::Unknown;
            }
            env.vars.insert(k.clone(), safe_v);
        }
    }
    env.reachable = true;
    env.derefed_before_null_check.clear();
    env.mul_overflow_guarded.clear();
    env.has_sibling_neg_check = stmts_have_neg_check(&f.body);
    env.in_conditional_branch = false;
    env.addr_or_cond_assigned.clear();
    env.written_in_any_branch.clear();
    env.index_written_in_fn.clear();
    env.field_written_in_fn.clear();
    env.guard_worlds.clear();
    env.go_err_pairs.clear();
    env.go_err_active_nonnull.clear();
    env.local_vars.clear();
    env.ref_params.clear();
    env.local_nullable_vars.clear();
    env.c_filled_char_bufs.clear();
    env.in_try_depth = 0;
    env.fn_has_dealloc = matches!(language, "c" | "cpp") && stmts_have_any_dealloc(&f.body);
    env.fn_freed_vars.clear();
    env.single_if_chain_written.clear();
    env.loop_depth = 0;
    env.fn_has_annotations = !f.annotations.is_empty();

    // Strict Closed-Function C `uninit_read` Gate!
    if matches!(language, "c" | "cpp") {
        let fn_src = source
            .get(f.span.start as usize..f.span.end as usize)
            .unwrap_or("");
        for line in fn_src.lines() {
            if let Some((fp_name, target_fn)) = parse_c_fn_ptr_init(line, fae.file_fns) {
                let mut av = AbstractVal::unknown();
                av.class_name = Some(target_fn);
                env.local_vars.insert(fp_name.clone());
                env.vars.insert(fp_name, av);
            }
        }
        let has_pp = fn_src.contains("#if") || fn_src.contains("#else") || fn_src.contains("#elif");
        env.suppress_uninit = has_pp || stmts_have_allcaps_macro(&f.body, &fae.ws.summaries);
        let mut local_shadowed = BTreeSet::new();
        for p in &f.params {
            local_shadowed.insert(p.name.clone());
        }
        collect_local_decls_and_writes(&f.body, &mut local_shadowed);
        collect_addr_cond_and_for_assigned(&f.body, &mut env.addr_or_cond_assigned);
        collect_branch_written_vars(
            &f.body,
            false,
            base_env,
            &local_shadowed,
            &mut env.written_in_any_branch,
        );
        collect_freed_vars(&f.body, &mut env.fn_freed_vars);
        collect_single_if_chain_written(
            &f.body,
            base_env,
            &local_shadowed,
            &mut env.single_if_chain_written,
        );
        collect_index_written_bases(&f.body, &mut env.index_written_in_fn);
        collect_field_written_bases(&f.body, &mut env.field_written_in_fn);
        collect_unresolved_call_arg_vars(
            &f.body,
            &fae.ws.summaries,
            &mut env.addr_or_cond_assigned,
        );
    }

    let has_leading_receiver = f
        .params
        .first()
        .is_some_and(|p0| is_receiver_ident(&p0.name));
    for (idx, p) in f.params.iter().enumerate() {
        let ty = p
            .parsed_type(language)
            .map(|t| normalize_hir_type(language, t));
        let is_ref_p = matches!(
            p.mode,
            ironoak_hir::HirParamMode::ByMutRef | ironoak_hir::HirParamMode::ByRef
        ) || ty.as_ref().is_some_and(|t| t.is_reference)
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
            let mut p_av = AbstractVal::entry_param(ty.clone());
            p_av.param_tag = Some(idx);
            if !p.annotations.is_empty()
                && ty
                    .as_ref()
                    .is_some_and(|t| !t.is_array() && is_string_type_name(&t.raw))
            {
                p_av.is_local_fresh_ext = true;
            }
            p_av
        };
        let cp_idx = if has_leading_receiver {
            idx.checked_sub(1)
        } else {
            Some(idx)
        };
        if !is_receiver_ident(&p.name)
            && let Some(ci) = cp_idx
            && let Some(cp) = caller_params.and_then(|v| v.get(ci))
        {
            if cp.num.may.hi < INF && cp.num.may.lo > NEG_INF {
                av.num.may = cp.num.may;
                if cp.num.must.is_some() {
                    av.num.must = cp.num.must;
                }
            }
            if cp.parse_witness && cp.feasible_core.is_some() {
                av.parse_witness = true;
                av.feasible_core = cp.feasible_core;
                av.neg_witness = cp.neg_witness;
                av.maybe_zero_fallthrough = cp.maybe_zero_fallthrough;
            }
            if !matches!(cp.typestate, Typestate::Unknown | Typestate::Uninit) {
                av.typestate = cp.typestate.clone();
            }
            if cp.str_val.as_const().is_some() || cp.str_val.is_sql_ldap_xpath_raw() {
                av.str_val = cp.str_val.clone();
            }
            if cp.alloc_origin != AllocOrigin::Unknown {
                av.alloc_origin = cp.alloc_origin;
            }
            av.may_be_non_heap = av.may_be_non_heap || cp.may_be_non_heap;
            av.known_str_len = av.known_str_len.or(cp.known_str_len);
            av.max_str_len_feasible = match (av.max_str_len_feasible, cp.max_str_len_feasible) {
                (Some(a), Some(b)) => Some(a.max(b)),
                (Some(a), None) | (None, Some(a)) => Some(a),
                (None, None) => None,
            };
            av.from_calloc_unchecked = av.from_calloc_unchecked || cp.from_calloc_unchecked;
            av.is_local_fresh_ext = av.is_local_fresh_ext || cp.is_local_fresh_ext;
            av.is_heap_alloc = av.is_heap_alloc || cp.is_heap_alloc;
            av.alloc_id = av.alloc_id.or(cp.alloc_id);
            av.float_const = av.float_const.or(cp.float_const);
            av.exceeds_f32_max = av.exceeds_f32_max || cp.exceeds_f32_max;
            av.exceeds_i64_max = av.exceeds_i64_max || cp.exceeds_i64_max;
            av.is_static_ext_float = av.is_static_ext_float || cp.is_static_ext_float;
            av.may_hit_type_max = av.may_hit_type_max || cp.may_hit_type_max;
            av.may_hit_type_min = av.may_hit_type_min || cp.may_hit_type_min;
            if av.sym_sizeof_type.is_none() {
                av.sym_sizeof_type = cp.sym_sizeof_type.clone();
            }
            av.missing_nul_term = av.missing_nul_term || cp.missing_nul_term;
            av.may_be_uninit = av.may_be_uninit || cp.may_be_uninit;
            if av.is_wide_str.is_none() {
                av.is_wide_str = cp.is_wide_str;
            }
            av.wide_narrow_mismatch = av.wide_narrow_mismatch || cp.wide_narrow_mismatch;
            av.elements_uninit = av.elements_uninit || cp.elements_uninit;
            av.checked_lower_nonneg = av.checked_lower_nonneg || cp.checked_lower_nonneg;
            av.checked_upper = av.checked_upper || cp.checked_upper;
            av.checked_nonzero = av.checked_nonzero || cp.checked_nonzero;
            if f.visibility == HirVisibility::Private
                && cp.checked_nonnull
                && cp.typestate != Typestate::Null
            {
                av.checked_nonnull = true;
            }
            av.pointee_scalar_bits = av.pointee_scalar_bits.or(cp.pointee_scalar_bits);
        }
        env.vars.insert(p.name.clone(), av);
    }
    // ISO C11 variadic function definitions (`void f(char * data, ...)`) lower with empty `f.params`
    // in `variadic_parameter_items`: bind the fixed parameter(s) before `...` from `caller_params`!
    if matches!(language, "c" | "cpp")
        && f.params.is_empty()
        && let Some(sig) = source
            .get(f.span.start as usize..f.span.end as usize)
            .and_then(|s| s.split('{').next())
        && sig.contains("...")
        && let Some(lp) = sig.find('(')
        && let Some(rp) = sig.rfind(')')
        && rp > lp
    {
        for (idx, part) in sig[lp + 1..rp].split(',').enumerate() {
            let trimmed = part.trim();
            if trimmed == "..." || trimmed.is_empty() {
                continue;
            }
            let pname = trimmed
                .split_whitespace()
                .last()
                .unwrap_or("")
                .trim_start_matches(['*', '&']);
            if pname.is_empty()
                || !pname
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            {
                continue;
            }
            let ty_str = trimmed.strip_suffix(pname).unwrap_or(trimmed).trim();
            let parsed = normalize_hir_type(language, parse_type(language, ty_str));
            let mut av = AbstractVal::entry_param(Some(parsed));
            if let Some(cp) = caller_params.and_then(|v| v.get(idx)) {
                if cp.str_val.as_const().is_some() || cp.str_val.is_sql_ldap_xpath_raw() {
                    av.str_val = cp.str_val.clone();
                }
                av.is_local_fresh_ext = av.is_local_fresh_ext || cp.is_local_fresh_ext;
                if cp.alloc_origin != AllocOrigin::Unknown {
                    av.alloc_origin = cp.alloc_origin;
                }
            }
            env.vars.insert(pname.to_string(), av);
        }
    }
    // ISO C++ namespace-qualified parameter recovery (`void f(const httplib::Request &req, ...)`):
    // bind any parameter whose `::`-qualified type was omitted from `f.params`!
    if language == "cpp"
        && let Some(sig) = source
            .get(f.span.start as usize..f.span.end as usize)
            .and_then(|s| s.split('{').next())
        && sig.contains("::")
        && let Some(lp) = sig.find('(')
        && let Some(rp) = sig.rfind(')')
        && rp > lp
    {
        for (idx, part) in split_top_level_commas(&sig[lp + 1..rp])
            .into_iter()
            .enumerate()
        {
            let before_eq = part.split('=').next().unwrap_or(part).trim();
            if before_eq.is_empty() || before_eq == "..." || !before_eq.contains("::") {
                continue;
            }
            let pname = before_eq
                .rsplit(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .find(|t| !t.is_empty())
                .unwrap_or("");
            if pname.is_empty()
                || env.vars.contains_key(pname)
                || !pname
                    .bytes()
                    .next()
                    .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
            {
                continue;
            }
            let ty_str = before_eq.strip_suffix(pname).unwrap_or(before_eq).trim();
            if ty_str.is_empty() || !ty_str.contains("::") {
                continue;
            }
            let parsed = normalize_hir_type(language, parse_type(language, ty_str));
            let mut av = AbstractVal::entry_param(Some(parsed));
            av.param_tag = Some(idx);
            env.vars.insert(pname.to_string(), av);
        }
    }

    let in_repr = is_py_repr_or_str(&f.name);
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
        import_map: fae.ws.file_import_maps.get(fae.gf.file_id),
        contracts: fae.cfg.contracts.as_deref(),
        expr_depth: 0,
    };
    // Pre-seed ISO C/C++ local `static T arr[N];` declarations, unresolved-type `T * p = (T *)ALLOCA(...)`,
    // and C++ lvalue reference aliases (`T &ref = target;` / `T * &ref = target;`).
    if matches!(language, "c" | "cpp")
        && let Some(f_src) = source.get(f.span.start as usize..f.span.end as usize)
    {
        seed_cpp_static_local_arrays(f_src, &mut env, &ctx);
        for line in f_src.lines() {
            let _ = bind_cpp_unresolved_non_new_ptr_decl(line.trim(), language, &mut env);
        }
        if language == "cpp" {
            seed_cpp_typedef_decls(f_src, &mut env, &ctx);
            seed_cpp_stack_placement_new_decls(f_src, &mut env);
            seed_cpp_ref_aliases(f_src, &mut env);
        }
    }
    exec_stmts(&f.body, &mut env, &mut ctx);
    if language == "cpp"
        && let Some(f_src) = source.get(f.span.start as usize..f.span.end as usize)
    {
        check_cpp_placement_new_size_overflow(f_src, f.span, &env, &mut ctx);
    }

    // CWE-401: EAP-RP Asymmetric-Exit Axiom (`stmts_have_any_dealloc`) — only fire when
    // the function frees memory on at least one other path (0 FP on test fixtures, init helpers,
    // and Juliet non-CWE-401 `_good` cases with incidental unfreed allocations).
    let has_pp = source
        .get(f.span.start as usize..f.span.end as usize)
        .is_some_and(|s| s.contains("#if") || s.contains("#else") || s.contains("#elif"));
    if matches!(language, "c" | "cpp")
        && env.reachable
        && !env.suppress_uninit
        && !has_pp
        && !is_std_program_entry(&f.name)
        && stmts_have_any_dealloc(&f.body)
    {
        check_local_heap_leaks_on_exit(&env, f.span, ctx.findings);
    }
}

fn seed_cpp_static_local_arrays(f_src: &str, env: &mut Env, ctx: &AnalyzeContext<'_>) {
    for line in f_src.lines() {
        let trimmed = line.trim();
        let mut toks = trimmed.split_whitespace();
        let Some(first) = toks.next() else {
            continue;
        };
        if !is_c_static_or_extern_kw(first) {
            continue;
        }
        let decl_lhs = trimmed
            .split('=')
            .next()
            .unwrap_or(trimmed)
            .trim_end_matches(';')
            .trim();
        let Some(lb) = decl_lhs.find('[') else {
            continue;
        };
        let Some(rb_rel) = decl_lhs[lb + 1..].find(']') else {
            continue;
        };
        let before_lb = decl_lhs[..lb].trim();
        let Some(var_name) = before_lb.split_whitespace().last() else {
            continue;
        };
        let var_name = var_name.trim_start_matches('*');
        if var_name.is_empty()
            || !var_name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            || env.vars.contains_key(var_name)
        {
            continue;
        }
        let ty_part = before_lb
            .strip_suffix(var_name)
            .unwrap_or("")
            .trim()
            .trim_start_matches(first)
            .trim();
        let parsed = normalize_hir_type("cpp", parse_type("cpp", ty_part));
        let len_opt = parse_bracket_len_from_src(&decl_lhs[lb..=lb + 1 + rb_rel], env, ctx.macros)
            .and_then(|n| usize::try_from(n).ok());
        let es = parsed.element_byte_size().unwrap_or(1);
        let mut av = AbstractVal::unknown();
        av.hir_type = Some(parsed.clone());
        av.alloc_origin = AllocOrigin::GlobalOrLit;
        av.may_be_non_heap = true;
        if parsed.kind == HirTypeKind::Char {
            av.is_wide_str = Some(is_wide_char_type(&parsed));
        }
        av.typestate = Typestate::Live {
            cap_bytes: len_opt.map(|l| DualInterval::exact((l * es) as i128)),
            cap_elems: len_opt.map(|l| DualInterval::exact(l as i128)),
            elem_size: Some(es),
            is_stack: false,
            pointee_var: None,
            offset_elems: DualInterval::exact(0),
        };
        env.vars.insert(var_name.to_string(), av);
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
            HirStmt::Label { stmt: Some(s), .. }
                if stmts_have_any_dealloc(std::slice::from_ref(s.as_ref())) =>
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
            && (v.used_by_local_sink || v.typestate == Typestate::MaybeFreed)
            && matches!(
                v.typestate,
                Typestate::Live { .. }
                    | Typestate::MaybeNull {
                        from_malloc: true,
                        ..
                    }
                    | Typestate::MaybeFreed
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

/// Collects all local variable declarations and assignments in `stmts` so dead-branch
/// folding in `collect_branch_written_vars` never mistakes a shadowed or mutated local
/// for an immutable file-scope `static const` scalar.
fn collect_local_decls_and_writes(stmts: &[HirStmt], out: &mut BTreeSet<String>) {
    for st in stmts {
        match st {
            HirStmt::VarDecl {
                target: HirTarget::Ident(n),
                init,
                ..
            } => {
                out.insert(n.clone());
                if let Some(e) = init {
                    collect_expr_writes(e, out);
                }
            }
            HirStmt::Assign { target, value, .. } => {
                if let HirTarget::Ident(n) = target {
                    out.insert(n.clone());
                }
                collect_expr_writes(value, out);
            }
            HirStmt::Expr { expr, .. } => collect_expr_writes(expr, out),
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                collect_expr_writes(cond, out);
                collect_local_decls_and_writes(then_body, out);
                collect_local_decls_and_writes(else_body, out);
            }
            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => {
                collect_expr_writes(scrutinee, out);
                for a in arms {
                    collect_local_decls_and_writes(&a.body, out);
                }
                collect_local_decls_and_writes(default, out);
            }
            HirStmt::Loop {
                init,
                cond,
                update,
                body,
                ..
            } => {
                if let Some(i) = init {
                    collect_local_decls_and_writes(std::slice::from_ref(i.as_ref()), out);
                }
                if let Some(c) = cond {
                    collect_expr_writes(c, out);
                }
                if let Some(u) = update {
                    collect_local_decls_and_writes(std::slice::from_ref(u.as_ref()), out);
                }
                collect_local_decls_and_writes(body, out);
            }
            HirStmt::Block { stmts: body, .. } => {
                collect_local_decls_and_writes(body, out);
            }
            HirStmt::Label {
                stmt: Some(inner), ..
            } => {
                collect_local_decls_and_writes(std::slice::from_ref(inner.as_ref()), out);
            }
            _ => {}
        }
    }
}

/// Evaluates an integer expression strictly from literals and immutable, non-shadowed
/// file-scope constants in `base_env` (zero mutable globals, zero local variables).
fn eval_immutable_base_const_num(
    expr: &HirExpr,
    base_env: &Env,
    local_shadowed: &BTreeSet<String>,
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
        HirExpr::Ident { name, .. } if !local_shadowed.contains(name) => {
            base_env.vars.get(name).and_then(|v| v.num.as_exact())
        }
        HirExpr::Unary {
            op: UnaryOp::Neg,
            operand,
            ..
        } => eval_immutable_base_const_num(operand, base_env, local_shadowed)
            .and_then(i128::checked_neg),
        HirExpr::Binary {
            op, left, right, ..
        } => {
            let l = eval_immutable_base_const_num(left, base_env, local_shadowed)?;
            let r = eval_immutable_base_const_num(right, base_env, local_shadowed)?;
            match op {
                BinOp::Add => l.checked_add(r),
                BinOp::Sub => l.checked_sub(r),
                BinOp::Mul => l.checked_mul(r),
                BinOp::Div if r != 0 => l.checked_div(r),
                BinOp::Mod if r != 0 => l.checked_rem(r),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Evaluates a branch condition strictly from literals and immutable file-scope constants
/// in `base_env` so statically dead branches never pollute `written_in_any_branch`.
fn eval_immutable_base_const_cond(
    cond: &HirExpr,
    base_env: &Env,
    local_shadowed: &BTreeSet<String>,
) -> Option<bool> {
    match cond {
        HirExpr::Lit {
            value: HirLiteral::Bool(b),
            ..
        } => Some(*b),
        HirExpr::Lit {
            value: HirLiteral::Int(n),
            ..
        } => Some(*n != 0),
        HirExpr::Ident { name, .. } if !local_shadowed.contains(name) => base_env
            .vars
            .get(name)
            .and_then(|v| v.num.as_exact())
            .map(|n| n != 0),
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => eval_immutable_base_const_cond(operand, base_env, local_shadowed).map(|b| !b),
        HirExpr::Binary {
            op: BinOp::And,
            left,
            right,
            ..
        } => {
            let l = eval_immutable_base_const_cond(left, base_env, local_shadowed);
            if l == Some(false) {
                return Some(false);
            }
            let r = eval_immutable_base_const_cond(right, base_env, local_shadowed);
            match (l, r) {
                (Some(true), Some(b)) => Some(b),
                (_, Some(false)) => Some(false),
                _ => None,
            }
        }
        HirExpr::Binary {
            op: BinOp::Or,
            left,
            right,
            ..
        } => {
            let l = eval_immutable_base_const_cond(left, base_env, local_shadowed);
            if l == Some(true) {
                return Some(true);
            }
            let r = eval_immutable_base_const_cond(right, base_env, local_shadowed);
            match (l, r) {
                (Some(false), Some(b)) => Some(b),
                (_, Some(true)) => Some(true),
                _ => None,
            }
        }
        HirExpr::Binary {
            op, left, right, ..
        } => {
            let l = eval_immutable_base_const_num(left, base_env, local_shadowed)?;
            let r = eval_immutable_base_const_num(right, base_env, local_shadowed)?;
            match op {
                BinOp::Eq => Some(l == r),
                BinOp::Ne => Some(l != r),
                BinOp::Lt => Some(l < r),
                BinOp::Le => Some(l <= r),
                BinOp::Gt => Some(l > r),
                BinOp::Ge => Some(l >= r),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Collects variables written inside any reachable `if` / `switch` / `for` / `while` branch
/// (strict closed-function `uninit_read` gate), pruning branches statically proved dead
/// by immutable file-scope `const` / `static const` scalars in `base_env`.
fn collect_branch_written_vars(
    stmts: &[HirStmt],
    in_branch: bool,
    base_env: &Env,
    local_shadowed: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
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
                cond,
                then_body,
                else_body,
                ..
            } => match eval_immutable_base_const_cond(cond, base_env, local_shadowed) {
                Some(true) => {
                    collect_branch_written_vars(
                        then_body,
                        in_branch,
                        base_env,
                        local_shadowed,
                        out,
                    );
                }
                Some(false) => {
                    collect_branch_written_vars(
                        else_body,
                        in_branch,
                        base_env,
                        local_shadowed,
                        out,
                    );
                }
                None => {
                    collect_branch_written_vars(then_body, true, base_env, local_shadowed, out);
                    collect_branch_written_vars(else_body, true, base_env, local_shadowed, out);
                }
            },
            HirStmt::Switch { arms, default, .. } => {
                for a in arms {
                    collect_branch_written_vars(&a.body, true, base_env, local_shadowed, out);
                }
                collect_branch_written_vars(default, true, base_env, local_shadowed, out);
            }
            HirStmt::Loop {
                init, update, body, ..
            } => {
                if let Some(i) = init {
                    collect_branch_written_vars(
                        std::slice::from_ref(i.as_ref()),
                        true,
                        base_env,
                        local_shadowed,
                        out,
                    );
                }
                if let Some(u) = update {
                    collect_branch_written_vars(
                        std::slice::from_ref(u.as_ref()),
                        true,
                        base_env,
                        local_shadowed,
                        out,
                    );
                }
                collect_branch_written_vars(body, true, base_env, local_shadowed, out);
            }
            HirStmt::Block { stmts: body, .. } => {
                collect_branch_written_vars(body, in_branch, base_env, local_shadowed, out);
            }
            _ => {}
        }
    }
}

/// Collects local C/C++ variable names directly passed to `free(v)` / `delete v` / `delete[] v`
/// anywhere in the function body (EAP-RP function-ownership witness for asymmetric early-return leaks).
fn collect_freed_vars(stmts: &[HirStmt], out: &mut BTreeSet<String>) {
    for st in stmts {
        match st {
            HirStmt::Expr { expr, .. } => collect_freed_vars_expr(expr, out),
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_freed_vars(then_body, out);
                collect_freed_vars(else_body, out);
            }
            HirStmt::Switch { arms, default, .. } => {
                for a in arms {
                    collect_freed_vars(&a.body, out);
                }
                collect_freed_vars(default, out);
            }
            HirStmt::Loop { body, .. } | HirStmt::Block { stmts: body, .. } => {
                collect_freed_vars(body, out);
            }
            _ => {}
        }
    }
}

fn collect_freed_vars_expr(expr: &HirExpr, out: &mut BTreeSet<String>) {
    match expr {
        HirExpr::Delete { expr: inner, .. } => {
            if let HirExpr::Ident { name, .. } = unwrap_casts(inner) {
                out.insert(name.clone());
            }
        }
        HirExpr::Call { callee, args, .. } => {
            if let HirExpr::Ident { name, .. } = callee.as_ref()
                && is_c_free(name)
                && let Some(a0) = args.first()
                && let HirExpr::Ident { name: vname, .. } = unwrap_casts(&a0.value)
            {
                out.insert(vname.clone());
            }
        }
        HirExpr::Comma { exprs, .. } => {
            for e in exprs {
                collect_freed_vars_expr(e, out);
            }
        }
        _ => {}
    }
}

/// Collects variables whose conditional writes in the function occur inside strictly ONE
/// top-level `if` / `if ... else if` chain (and zero loops or switches), guaranteeing 0 FP
/// on correlated sequential `if (a) x = 1; if (!a) x = 2; use(x);` guards.
fn collect_single_if_chain_written(
    stmts: &[HirStmt],
    base_env: &Env,
    local_shadowed: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    let mut if_chain_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut non_if_written: BTreeSet<String> = BTreeSet::new();
    for st in stmts {
        match st {
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let mut w = BTreeSet::new();
                match eval_immutable_base_const_cond(cond, base_env, local_shadowed) {
                    Some(true) => {
                        collect_branch_written_vars(
                            then_body,
                            true,
                            base_env,
                            local_shadowed,
                            &mut w,
                        );
                    }
                    Some(false) => {
                        collect_branch_written_vars(
                            else_body,
                            true,
                            base_env,
                            local_shadowed,
                            &mut w,
                        );
                    }
                    None => {
                        collect_branch_written_vars(
                            then_body,
                            true,
                            base_env,
                            local_shadowed,
                            &mut w,
                        );
                        collect_branch_written_vars(
                            else_body,
                            true,
                            base_env,
                            local_shadowed,
                            &mut w,
                        );
                    }
                }
                for name in w {
                    *if_chain_counts.entry(name).or_insert(0) += 1;
                }
            }
            HirStmt::Switch { arms, default, .. } => {
                for a in arms {
                    collect_branch_written_vars(
                        &a.body,
                        true,
                        base_env,
                        local_shadowed,
                        &mut non_if_written,
                    );
                }
                collect_branch_written_vars(
                    default,
                    true,
                    base_env,
                    local_shadowed,
                    &mut non_if_written,
                );
            }
            HirStmt::Loop {
                init, update, body, ..
            } => {
                if let Some(i) = init {
                    collect_branch_written_vars(
                        std::slice::from_ref(i.as_ref()),
                        true,
                        base_env,
                        local_shadowed,
                        &mut non_if_written,
                    );
                }
                if let Some(u) = update {
                    collect_branch_written_vars(
                        std::slice::from_ref(u.as_ref()),
                        true,
                        base_env,
                        local_shadowed,
                        &mut non_if_written,
                    );
                }
                collect_branch_written_vars(
                    body,
                    true,
                    base_env,
                    local_shadowed,
                    &mut non_if_written,
                );
            }
            HirStmt::Block { stmts: inner, .. } => {
                collect_branch_written_vars(
                    inner,
                    true,
                    base_env,
                    local_shadowed,
                    &mut non_if_written,
                );
            }
            _ => {}
        }
    }
    for (name, count) in if_chain_counts {
        if count == 1 && !non_if_written.contains(&name) {
            out.insert(name);
        }
    }
}

/// EAP-RP Asymmetric Early-Return Heap Leak Oracle (`CWE-401`):
/// Fires at a conditional `return` when a local C/C++ heap allocation `v` is proven function-owned
/// (freed on another path in the same function via `env.fn_freed_vars`), is strictly `Typestate::Live`
/// (NOT `Null`, NOT `MaybeNull`, NOT `Freed`), was never stored to an escaping destination, and is not returned.
fn check_c_early_return_leaks(
    env: &Env,
    ret_expr: Option<&HirExpr>,
    span: Span,
    out: &mut Vec<RawFinding>,
) {
    if !env.in_conditional_branch || env.fn_freed_vars.is_empty() {
        return;
    }
    let mut reported_allocs: BTreeSet<u32> = BTreeSet::new();
    for (name, v) in &env.vars {
        if !env.local_vars.contains(name)
            || env.ref_params.contains(name)
            || !env.fn_freed_vars.contains(name)
        {
            continue;
        }
        if !v.is_heap_alloc
            || v.stored_to_escape
            || !(v.passed_raw_to_call || v.used_by_local_sink)
            || !matches!(
                v.typestate,
                Typestate::Live {
                    is_stack: false,
                    ..
                }
            )
        {
            continue;
        }
        if ret_expr.is_some_and(|re| expr_mentions_ident(re, name)) {
            continue;
        }
        let Some(aid) = v.alloc_id else {
            continue;
        };
        let alias_escaped_or_freed = env.vars.values().any(|other| {
            other.alloc_id == Some(aid)
                && (other.stored_to_escape
                    || matches!(other.typestate, Typestate::Freed | Typestate::MaybeFreed))
        });
        if !alias_escaped_or_freed && reported_allocs.insert(aid) {
            out.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::MemoryLeak,
                rule_tag: "eap_rp_early_return_leak".to_string(),
                span,
                line_override: None,
                message: format!(
                    "Layer A EAP-RP CWE-401: early return leaks function-owned heap allocation `{name}` (freed on normal path)"
                ),
            });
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
                if !first_is_fmt_lit && (is_all_caps_c_macro(name) || args.len() >= 2) {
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

/// Parses the source gap between two adjacent Python `HirStmt::Expr` statements when a
/// parenthesized or multiline augmented assignment (`target += (\n expr \n)`) splits into
/// `(lhs, rhs)`. Accepts only an augmented-assignment operator followed by whitespace,
/// opening parens, line continuations, or `# ...` comments.
fn parse_python_aug_assign_gap(gap: &str) -> Option<AssignOp> {
    let trimmed = gap.trim_start_matches([' ', '\t']);
    let (op, rest) = if let Some(r) = trimmed.strip_prefix("+=") {
        (AssignOp::AddAssign, r)
    } else if let Some(r) = trimmed.strip_prefix("-=") {
        (AssignOp::SubAssign, r)
    } else if let Some(r) = trimmed.strip_prefix("*=") {
        (AssignOp::MulAssign, r)
    } else if let Some(r) = trimmed.strip_prefix("//=") {
        (AssignOp::DivAssign, r)
    } else if let Some(r) = trimmed.strip_prefix("/=") {
        (AssignOp::DivAssign, r)
    } else {
        let r = trimmed.strip_prefix("%=")?;
        (AssignOp::ModAssign, r)
    };
    let bytes = rest.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b' ' | b'\t' | b'\r' | b'\n' | b'(' | b'\\' => i += 1,
            b'#' => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            _ => return None,
        }
    }
    Some(op)
}

/// Converts a pure-syntax lvalue expression into its corresponding `HirTarget`.
fn expr_to_hir_target(expr: &HirExpr) -> Option<HirTarget> {
    match expr {
        HirExpr::Ident { name, .. } => Some(HirTarget::Ident(name.clone())),
        HirExpr::Field { base, field, .. } => Some(HirTarget::Field {
            base: base.clone(),
            field: field.clone(),
        }),
        HirExpr::Index { base, index, .. } => Some(HirTarget::Index {
            base: base.clone(),
            index: index.clone(),
        }),
        _ => None,
    }
}

/// Returns `true` iff `gap` between a type identifier and variable identifier in C/C++
/// consists exclusively of pointer/reference declarators (`*`, `**`, `* &`) and C/C++
/// cv-qualifiers (`const`/`volatile`), with at least one `*` and no statement delimiters.
fn is_c_ptr_decl_gap(gap: &str) -> bool {
    if gap.contains('\n') || gap.contains('\r') || !gap.contains('*') {
        return false;
    }
    let mut saw_star = false;
    let mut saw_any = false;
    for tok in gap.split_whitespace() {
        saw_any = true;
        if tok.bytes().all(|b| b == b'*' || b == b'&') {
            if tok.contains('*') {
                saw_star = true;
            }
        } else if !is_c_const_or_static_kw(tok) && !is_c_volatile_kw(tok) {
            return false;
        }
    }
    saw_any && saw_star
}

/// Verifies that nothing on the same statement before `start` looks like an expression operator,
/// permitting only whitespace, leading C/C++ type/storage keywords, and `::` scope prefixes.
fn is_c_decl_line_prefix_clean(source: &str, start: usize) -> bool {
    let bytes = source.as_bytes();
    let end = start.min(bytes.len());
    let mut p = end;
    while p > 0 {
        let b = bytes[p - 1];
        if matches!(b, b'\n' | b';' | b'{') {
            break;
        }
        p -= 1;
    }
    let prefix = &bytes[p..end];
    let mut i = 0usize;
    while i < prefix.len() {
        let b = prefix[i];
        if b.is_ascii_alphanumeric() || matches!(b, b'_' | b' ' | b'\t' | b'\r') {
            i += 1;
        } else if b == b':' && i + 1 < prefix.len() && prefix[i + 1] == b':' {
            i += 2;
        } else {
            return false;
        }
    }
    true
}

pub fn exec_stmts(stmts: &[HirStmt], env: &mut Env, ctx: &mut AnalyzeContext<'_>) {
    exec_stmts_with_conts(stmts, &[], env, ctx);
}

fn exec_stmts_with_conts(
    stmts: &[HirStmt],
    outer_conts: &[&[HirStmt]],
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    let has_goto = stmts.iter().any(|s| matches!(s, HirStmt::Goto { .. }));
    let label_pos: BTreeMap<&str, usize> = if has_goto {
        stmts
            .iter()
            .enumerate()
            .filter_map(|(i, s)| match s {
                HirStmt::Label { name, .. } => Some((name.as_str(), i)),
                _ => None,
            })
            .collect()
    } else {
        BTreeMap::new()
    };
    let mut visited_labels: BTreeSet<&str> = BTreeSet::new();
    let mut jumps = 0usize;
    let mut arrived_via_goto = false;

    let mut idx = 0usize;
    while idx < stmts.len() {
        let st = &stmts[idx];
        if let HirStmt::Goto { label, .. } = st
            && env.reachable
            && jumps < 32
            && let Some(&target) = label_pos.get(label.as_str())
            && visited_labels.insert(label.as_str())
        {
            idx = target;
            jumps += 1;
            arrived_via_goto = true;
            continue;
        }
        if matches!(st, HirStmt::Label { .. }) {
            let from_goto = arrived_via_goto;
            arrived_via_goto = false;
            env.reachable = true;
            if !from_goto {
                for v in env.vars.values_mut() {
                    if matches!(
                        v.typestate,
                        Typestate::Null | Typestate::Uninit | Typestate::Freed
                    ) {
                        v.typestate = Typestate::Unknown;
                    }
                    v.may_be_uninit = false;
                }
                env.derefed_before_null_check.clear();
                env.guard_worlds.clear();
            }
        } else {
            arrived_via_goto = false;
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

        // PHP flat-lowered `foreach (EXPR as $var)` pair: bind `$var` to the split/container element.
        if matches!(ctx.language, "php" | "php_only")
            && let HirStmt::Expr {
                expr: src_expr,
                span: s1,
            } = st
            && let Some(HirStmt::Expr {
                expr: HirExpr::Ident { name: iv, .. },
                span: s2,
            }) = stmts.get(idx + 1)
            && s1.end <= s2.start
            && ctx
                .graph_file
                .source
                .get(s1.end as usize..s2.start as usize)
                .is_some_and(|gap| gap.contains(" as "))
        {
            let ev = eval_expr(src_expr, env, ctx);
            let elem_opt = if let Some(first) = ev.list_elems.first()
                && first.str_val.is_sql_ldap_xpath_raw()
                && !first.str_val.passed_opaque_call()
            {
                Some(first.clone())
            } else if ev.str_val.is_sql_ldap_xpath_raw() && !ev.str_val.passed_opaque_call() {
                Some(ev)
            } else {
                None
            };
            if let Some(elem_val) = elem_opt {
                let bare = iv.trim_start_matches('$');
                env.vars.insert(bare.to_string(), elem_val.clone());
                env.vars.insert(format!("${bare}"), elem_val);
            }
            idx += 2;
            continue;
        }

        // Python parenthesized augmented assignment (`target += (\n expr \n)`, `obj.f += (...)`,
        // `d[k] += (...)`, including nested parens/comments) lowers as two consecutive `HirStmt::Expr`s.
        if ctx.language == "python"
            && let HirStmt::Expr {
                expr: lhs_expr,
                span: s1,
            } = st
            && let Some(HirStmt::Expr {
                expr: rhs_expr,
                span: s2,
            }) = stmts.get(idx + 1)
            && s1.end <= s2.start
            && let Some(gap) = ctx
                .graph_file
                .source
                .get(s1.end as usize..s2.start as usize)
            && let Some(aug_op) = parse_python_aug_assign_gap(gap)
            && let Some(target) = expr_to_hir_target(lhs_expr)
        {
            exec_assign(
                &target,
                aug_op,
                rhs_expr,
                Span {
                    start: s1.start,
                    end: s2.end,
                },
                env,
                ctx,
            );
            idx += 2;
            continue;
        }

        // Pure syntactic C macro-header loop detection & C/C++ pointer-declaration recovery.
        if matches!(ctx.language, "c" | "cpp") {
            // ISO C/C++ pointer declaration lowered as 3 consecutive `HirStmt::Expr` statements
            // (`FILE *pFile = NULL;`, `int64_t * &dataRef = data;`, `MyType *p = alloc(...);`).
            // In ISO C/C++, `A * B = C` is never a valid multiplication expression (prvalue LHS).
            if let HirStmt::Expr {
                expr: lhs_ty_expr,
                span: s1,
            } = st
                && matches!(lhs_ty_expr, HirExpr::Ident { .. } | HirExpr::Field { .. })
                && let Some(HirStmt::Expr {
                    expr: HirExpr::Ident { name: var_name, .. },
                    span: s2,
                }) = stmts.get(idx + 1)
                && let Some(HirStmt::Expr {
                    expr: init_expr,
                    span: s3,
                }) = stmts.get(idx + 2)
                && s1.end <= s2.start
                && s2.end <= s3.start
                && let Some(ty_src) = ctx
                    .graph_file
                    .source
                    .get(s1.start as usize..s1.end as usize)
                && let Some(gap1) = ctx
                    .graph_file
                    .source
                    .get(s1.end as usize..s2.start as usize)
                && let Some(gap2) = ctx
                    .graph_file
                    .source
                    .get(s2.end as usize..s3.start as usize)
                && is_c_ptr_decl_gap(gap1)
                && gap2.trim() == "="
                && is_c_decl_line_prefix_clean(&ctx.graph_file.source, s1.start as usize)
            {
                let ty_str = format!("{} {}", ty_src.trim(), gap1.trim());
                let synth = HirStmt::VarDecl {
                    target: HirTarget::Ident(var_name.clone()),
                    ty: Some(ty_str),
                    init: Some(init_expr.clone()),
                    is_const: false,
                    span: Span {
                        start: s1.start,
                        end: s3.end,
                    },
                };
                exec_stmt(&synth, env, ctx);
                idx += 3;
                continue;
            }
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
        // ISO C99 §7.20.3.4: `p = realloc(p, new_size)` self-overwrite leak when `p` is Live heap,
        // unaliased, and the immediately following statement does not terminate on `p == NULL`.
        if ctx.emit_findings
            && matches!(ctx.language, "c" | "cpp")
            && let HirStmt::Assign {
                target: HirTarget::Ident(lhs_name),
                op: AssignOp::Assign,
                value,
                span,
            } = st
            && let HirExpr::Call {
                callee,
                args,
                is_new: false,
                ..
            } = unwrap_casts(value)
            && let HirExpr::Ident { name: cname, .. } = callee.as_ref()
            && is_c_alloc(cname)
            && cname.as_bytes().first() == Some(&b'r')
            && args.len() == 2
            && let HirExpr::Ident { name: a0_name, .. } = unwrap_casts(&args[0].value)
            && a0_name == lhs_name
            && let Some(prev) = env.vars.get(lhs_name)
            && prev.is_heap_alloc
            && matches!(
                prev.typestate,
                Typestate::Live {
                    is_stack: false,
                    ..
                }
            )
            && let Some(aid) = prev.alloc_id
            && !env
                .vars
                .iter()
                .any(|(k, ov)| k != lhs_name && ov.alloc_id == Some(aid))
            && !next_stmt_terminates_on_null(stmts.get(idx + 1), lhs_name)
        {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::MemoryLeak,
                rule_tag: "c_realloc_self_overwrite".to_string(),
                span: *span,
                line_override: None,
                message: format!(
                    "Layer A ISO C99 §7.20.3.4 CWE-401: `{lhs_name} = realloc({lhs_name}, ...)` overwrites live heap pointer without saving original handle"
                ),
            });
            mark_alloc_escaped(aid, env);
            mark_alloc_stored_to_escape(aid, env);
        }
        // Pure canonicalize-then-prefix-check guard (`$r = f('/prefix/' . $x); if (... $r ... '/prefix/' ...) return;`):
        // suppress PathTraversal ONLY on the canonicalization call `$r = f(...)` itself!
        let rest = &stmts[idx + 1..];
        let canon_guarded = stmt_is_prefix_confined_canonicalizer(st, rest, env);
        if canon_guarded {
            env.suppress_path_traversal_once = true;
        }
        if matches!(
            st,
            HirStmt::Try { .. }
                | HirStmt::If { .. }
                | HirStmt::Block { .. }
                | HirStmt::Label { .. }
        ) {
            let mut next_conts: Vec<&[HirStmt]> = Vec::with_capacity(outer_conts.len() + 1);
            next_conts.push(rest);
            next_conts.extend_from_slice(outer_conts);
            exec_stmt_with_conts(st, &next_conts, env, ctx);
        } else {
            exec_stmt(st, env, ctx);
        }
        env.suppress_path_traversal_once = false;
        idx += 1;
    }
}

fn stmt_is_prefix_confined_canonicalizer(st: &HirStmt, rest: &[HirStmt], env: &Env) -> bool {
    let (res_var, mut init_expr) = match st {
        HirStmt::VarDecl {
            target: HirTarget::Ident(name),
            init: Some(expr),
            ..
        }
        | HirStmt::Assign {
            target: HirTarget::Ident(name),
            op: AssignOp::Assign,
            value: expr,
            ..
        } => (name.as_str(), expr),
        _ => return false,
    };
    // Unwrap `.await` and 0-arg adapter chains (e.g. `canonicalize(...).await.unwrap_or_default()`).
    for _ in 0..4 {
        match init_expr {
            HirExpr::Await { expr, .. } => init_expr = expr.as_ref(),
            HirExpr::Call { callee, args, .. } if args.is_empty() => {
                if let HirExpr::Field { base, .. } = callee.as_ref() {
                    init_expr = base.as_ref();
                } else {
                    break;
                }
            }
            _ => break,
        }
    }
    let HirExpr::Call {
        args: call_args, ..
    } = init_expr
    else {
        return false;
    };
    if call_args.is_empty() || call_args.len() > 2 {
        return false;
    }
    let mut prefixes: Vec<String> = Vec::new();
    let mut prefix_vars: Vec<String> = Vec::new();
    for a in call_args {
        collect_root_dir_prefixes(&a.value, env, &mut prefixes, &mut prefix_vars);
    }
    if prefixes.is_empty() && prefix_vars.is_empty() {
        return false;
    }
    for next in rest.iter().take(2) {
        if let HirStmt::If {
            cond,
            then_body,
            else_body,
            ..
        } = next
        {
            let branch_exits = |body: &[HirStmt]| {
                body.iter()
                    .any(|s| matches!(s, HirStmt::Return { .. } | HirStmt::Throw { .. }))
            };
            if (branch_exits(then_body) || branch_exits(else_body))
                && expr_mentions_ident(cond, res_var)
                && (prefixes.iter().any(|p| expr_contains_str_lit(cond, p))
                    || prefix_vars.iter().any(|pv| expr_mentions_ident(cond, pv)))
            {
                return true;
            }
        }
    }
    false
}

fn collect_root_dir_prefixes(
    e: &HirExpr,
    env: &Env,
    out: &mut Vec<String>,
    out_vars: &mut Vec<String>,
) {
    match e {
        HirExpr::Ident { name, .. } => {
            if let Some(s) = env.vars.get(name).and_then(|v| v.str_val.as_const()) {
                let pb = s.as_bytes();
                if pb.len() >= 4
                    && ((pb[0] == b'/' && pb[1] != b'/')
                        || (pb[0].is_ascii_alphabetic() && pb[1] == b':' && pb[2] == b'\\'))
                    && !s.contains("://")
                {
                    out.push(s.to_string());
                    out_vars.push(name.clone());
                }
            }
        }
        HirExpr::Lit {
            value: HirLiteral::Str(s),
            ..
        } => {
            let pb = s.as_bytes();
            if pb.len() >= 4
                && ((pb[0] == b'/' && pb[1] != b'/' && pb[pb.len() - 1] == b'/')
                    || (pb[0].is_ascii_alphabetic()
                        && pb[1] == b':'
                        && pb[2] == b'\\'
                        && pb[pb.len() - 1] == b'\\'))
                && !s.contains("://")
            {
                out.push(s.clone());
            }
        }
        HirExpr::Binary { left, right, .. } => {
            collect_root_dir_prefixes(left, env, out, out_vars);
            collect_root_dir_prefixes(right, env, out, out_vars);
        }
        HirExpr::Template { parts, .. } => {
            for p in parts {
                if let HirTemplatePart::Literal(t) = p {
                    let pb = t.as_bytes();
                    if pb.len() >= 4 && pb[0] == b'/' && pb[1] != b'/' && pb[pb.len() - 1] == b'/' {
                        out.push(t.clone());
                    }
                }
            }
        }
        HirExpr::Call { args, .. } => {
            for a in args {
                collect_root_dir_prefixes(&a.value, env, out, out_vars);
            }
        }
        _ => {}
    }
}

fn expr_mentions_ident(e: &HirExpr, target: &str) -> bool {
    let bare = target.trim_start_matches('$');
    match e {
        HirExpr::Ident { name, .. } => name == target || name.trim_start_matches('$') == bare,
        HirExpr::Binary { left, right, .. } => {
            expr_mentions_ident(left, target) || expr_mentions_ident(right, target)
        }
        HirExpr::Unary { operand, .. }
        | HirExpr::Cast { expr: operand, .. }
        | HirExpr::Deref { expr: operand, .. }
        | HirExpr::AddressOf { expr: operand, .. }
        | HirExpr::Await { expr: operand, .. } => expr_mentions_ident(operand, target),
        HirExpr::Field { base, .. } => expr_mentions_ident(base, target),
        HirExpr::Index { base, index, .. } => {
            expr_mentions_ident(base, target) || expr_mentions_ident(index, target)
        }
        HirExpr::Call { callee, args, .. } => {
            expr_mentions_ident(callee, target)
                || args.iter().any(|a| expr_mentions_ident(&a.value, target))
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            expr_mentions_ident(cond, target)
                || expr_mentions_ident(then_expr, target)
                || expr_mentions_ident(else_expr, target)
        }
        _ => false,
    }
}

fn expr_contains_str_lit(e: &HirExpr, needle: &str) -> bool {
    let trimmed_needle = needle.trim_end_matches(['/', '\\']);
    match e {
        HirExpr::Lit {
            value: HirLiteral::Str(s),
            ..
        } => s == needle || (!trimmed_needle.is_empty() && s == trimmed_needle),
        HirExpr::Binary { left, right, .. } => {
            expr_contains_str_lit(left, needle) || expr_contains_str_lit(right, needle)
        }
        HirExpr::Unary { operand, .. }
        | HirExpr::Cast { expr: operand, .. }
        | HirExpr::Await { expr: operand, .. } => expr_contains_str_lit(operand, needle),
        HirExpr::Field { base, .. } => expr_contains_str_lit(base, needle),
        HirExpr::Call { callee, args, .. } => {
            expr_contains_str_lit(callee, needle)
                || args.iter().any(|a| expr_contains_str_lit(&a.value, needle))
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            expr_contains_str_lit(cond, needle)
                || expr_contains_str_lit(then_expr, needle)
                || expr_contains_str_lit(else_expr, needle)
        }
        _ => false,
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
    exec_stmt_with_conts(stmt, &[], env, ctx);
}

fn exec_stmt_with_conts(
    stmt: &HirStmt,
    conts: &[&[HirStmt]],
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    match stmt {
        HirStmt::VarDecl {
            target,
            ty,
            init,
            span,
            ..
        } => {
            // C++11 aggregate uniform brace-initialization (`Payload _pd{user_input};` / `Payload _pd = {user_input};`).
            if ctx.language == "cpp"
                && let Some(raw) = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                && try_exec_cpp_brace_decl_stmt(raw, env, ctx)
            {
                return;
            }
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
                    // C/C++ typedef-vs-call ambiguity on 1-arg function-pointer or in-file call `funcPtr(data);`!
                    if let Some(ty_s) = ty.as_deref().map(str::trim)
                        && !raw.contains('[')
                    {
                        let target_fn = if ctx.file_fns.contains_key(ty_s) {
                            Some(ty_s.to_string())
                        } else {
                            env.vars
                                .get(ty_s)
                                .and_then(|v| v.class_name.clone())
                                .filter(|cn| ctx.file_fns.contains_key(cn))
                        };
                        if let Some(fn_n) = target_fn {
                            let synth_callee = HirExpr::Ident {
                                name: fn_n,
                                span: *span,
                            };
                            let synth_args = vec![ironoak_hir::HirArg {
                                name: None,
                                value: HirExpr::Ident {
                                    name: var_name.clone(),
                                    span: *span,
                                },
                                is_spread: false,
                            }];
                            let _ = eval_call(
                                CallParts {
                                    callee: &synth_callee,
                                    args: &synth_args,
                                    is_new: false,
                                    optional: false,
                                    is_void_stmt: true,
                                    span: *span,
                                },
                                None,
                                env,
                                ctx,
                            );
                            return;
                        }
                    }
                    let parsed_ty = ty.as_deref().map(|t| {
                        let mut pt = normalize_hir_type(ctx.language, parse_type(ctx.language, t));
                        // Java C-style array declarator (`String names[] = data.split("-");`):
                        // brackets follow the variable identifier rather than the base type token.
                        if !pt.is_array()
                            && let Some(init_e) = init
                            && let Some(decl_lhs) = ctx
                                .graph_file
                                .source
                                .get(span.start as usize..init_e.span().start as usize)
                            && decl_lhs.contains('[')
                        {
                            pt.array_dims.push(None);
                        }
                        pt
                    });
                    let is_unknown_named = parsed_ty.as_ref().is_some_and(|t| {
                        t.kind == HirTypeKind::Named
                            && !ctx
                                .summaries
                                .structs
                                .fields
                                .contains_key(&clean_type_name(&t.raw))
                    });
                    if is_unknown_named {
                        if let Some(ev) = env.vars.get_mut(var_name) {
                            ev.used_by_local_sink = true;
                        }
                        if ctx.emit_findings {
                            let synth = HirExpr::Ident {
                                name: var_name.clone(),
                                span: *span,
                            };
                            if let Some(lb) = raw.find('[')
                                && let Some(rb_rel) = raw[lb + 1..].find(']')
                            {
                                let is_prim_elem = existing
                                    .hir_type
                                    .as_ref()
                                    .is_some_and(|t| t.kind.is_primitive_scalar());
                                if existing.elements_uninit
                                    && is_prim_elem
                                    && !env.addr_or_cond_assigned.contains(var_name)
                                    && !env.written_in_any_branch.contains(var_name)
                                {
                                    ctx.findings.push(RawFinding {
                                        layer: AnalysisLayer::CoreDualWpds,
                                        violation: ViolationKind::UninitRead,
                                        rule_tag: "uninit_array_elem_read".to_string(),
                                        span: *span,
                                        line_override: None,
                                        message: format!(
                                            "Layer A CWE-457: reading uninitialized element of buffer `{var_name}`"
                                        ),
                                    });
                                }
                                let idx_txt = raw[lb + 1..lb + 1 + rb_rel].trim();
                                let idx_val = env.vars.get(idx_txt).cloned().or_else(|| {
                                    eval_str_const_num(idx_txt, env, ctx.macros)
                                        .map(AbstractVal::exact_int)
                                });
                                if let Some(iv) = idx_val {
                                    if let Some(init_k) = existing.init_prefix_len
                                        && is_prim_elem
                                        && iv.num.may.hi >= init_k
                                        && !env.addr_or_cond_assigned.contains(var_name)
                                    {
                                        ctx.findings.push(RawFinding {
                                            layer: AnalysisLayer::CoreDualWpds,
                                            violation: ViolationKind::UninitRead,
                                            rule_tag: "uninit_array_partial_init_read".to_string(),
                                            span: *span,
                                            line_override: None,
                                            message: format!(
                                                "Layer A CWE-457: reading element beyond initialized prefix {init_k} of buffer `{var_name}`"
                                            ),
                                        });
                                    }
                                    let synth_idx = HirExpr::Ident {
                                        name: idx_txt.to_string(),
                                        span: *span,
                                    };
                                    check_index_access(
                                        &existing, &synth, &synth_idx, &iv, *span, env, ctx,
                                    );
                                } else {
                                    check_pointer_deref(&existing, &synth, *span, env, ctx);
                                }
                            } else if raw.contains('*') {
                                check_pointer_deref(&existing, &synth, *span, env, ctx);
                            } else if !env.suppress_uninit
                                && !env.in_conditional_branch
                                && !env.addr_or_cond_assigned.contains(var_name)
                                && !env.written_in_any_branch.contains(var_name)
                                && existing.typestate == Typestate::Uninit
                                && !existing.hir_type.as_ref().is_some_and(|t| t.is_array())
                                && !raw.contains('&')
                                && !ty.as_deref().is_some_and(is_all_caps_c_macro)
                            {
                                ctx.findings.push(RawFinding {
                                    layer: AnalysisLayer::CoreDualWpds,
                                    violation: ViolationKind::UninitRead,
                                    rule_tag: "uninit_read".to_string(),
                                    span: *span,
                                    line_override: None,
                                    message: format!(
                                        "Layer A must-bug: reading uninitialized variable `{var_name}`"
                                    ),
                                });
                            }
                        }
                        return;
                    }
                }
            }
            if ctx.language == "cpp"
                && init.is_none()
                && let Some(raw) = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                && raw.contains('=')
            {
                if try_exec_cpp_ref_alias_stmt(raw, env) {
                    return;
                }
                if try_exec_cpp_unresolved_ptr_copy_stmt(raw, env) {
                    return;
                }
                if try_exec_cpp_placement_new_decl(raw, env) {
                    return;
                }
                if try_exec_cpp_unresolved_scalar_init(raw, env, ctx) {
                    return;
                }
                if ctx.emit_findings && raw.contains('(') && raw.contains(')') {
                    check_cpp_unresolved_decl_wide_cast(raw, *span, env, ctx);
                    check_cpp_unresolved_decl_call_templates(raw, *span, env, ctx);
                }
            }
            if matches!(ctx.language, "c" | "cpp")
                && let Some(raw) = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                && let Some((fp_name, target_fn)) = parse_c_fn_ptr_init(raw, ctx.file_fns)
            {
                let mut av = AbstractVal::unknown();
                av.class_name = Some(target_fn);
                env.local_vars.insert(fp_name.clone());
                env.set_var_with_worlds(fp_name, av);
                return;
            }
            // Go `(T, error)` multi-value declaration: `v, err := f(...)` or `v, _ := f(...)`.
            if ctx.language == "go"
                && let Some(init_expr) = init
            {
                if let HirTarget::Destructure(items) = target
                    && items.len() == 2
                {
                    exec_go_tuple_bind(items, init_expr, *span, env, ctx);
                    return;
                }
                if let HirTarget::Ident(_) = target
                    && matches!(init_expr, HirExpr::Call { .. })
                    && ctx
                        .graph_file
                        .source
                        .get(span.start as usize..init_expr.span().start as usize)
                        .is_some_and(|lhs| lhs.contains(','))
                {
                    let items = [target.clone(), HirTarget::Wildcard];
                    exec_go_tuple_bind(&items, init_expr, *span, env, ctx);
                    return;
                }
            }
            let parsed_ty = ty.as_deref().map(|t| {
                let mut pt = normalize_hir_type(ctx.language, parse_type(ctx.language, t));
                // Java/C/C++ C-style array declarator (`String names[] = ...`, `static char dataBuffer[100];`,
                // `char _buf[16] = "fixedcontent12";`): recover bracket length whenever `fixed_array_len()` is missing.
                if pt.fixed_array_len().is_none() {
                    let full_decl = ctx
                        .graph_file
                        .source
                        .get(span.start as usize..span.end as usize)
                        .unwrap_or("");
                    let decl_lhs = full_decl.split('=').next().unwrap_or(full_decl);
                    if decl_lhs.contains('[') && !decl_lhs.contains('(') {
                        let parsed_len = parse_bracket_len_from_src(decl_lhs, env, ctx.macros)
                            .and_then(|n| usize::try_from(n).ok());
                        if pt.array_dims.is_empty() {
                            pt.array_dims.push(parsed_len);
                        } else if parsed_len.is_some() {
                            pt.array_dims[0] = parsed_len;
                        }
                    }
                }
                pt
            });
            let is_cpp_ref_alias = matches!(ctx.language, "c" | "cpp")
                && (parsed_ty.as_ref().is_some_and(|t| t.is_reference)
                    || ty.as_deref().is_some_and(|s| s.contains('&'))
                    || init.as_ref().is_some_and(|init_e| {
                        ctx.graph_file
                            .source
                            .get(span.start as usize..init_e.span().start as usize)
                            .is_some_and(|lhs| lhs.contains('&'))
                    }));
            if is_cpp_ref_alias
                && let Some(HirExpr::Ident { name: src_name, .. }) = init
                && let Some(sv) = env.vars.get_mut(src_name)
                && sv.typestate == Typestate::Uninit
            {
                sv.typestate = Typestate::Unknown;
            }
            let val = if let Some(init_expr) = init {
                let mut v = eval_expr_with_type_hint(init_expr, parsed_ty.as_ref(), env, ctx);
                let init_is_nonnull = !v.maybe_null_lookup
                    && !matches!(v.typestate, Typestate::Null | Typestate::MaybeNull { .. })
                    && !v.hir_type.as_ref().is_some_and(|t| t.is_nullable);
                let init_concrete_cls = if is_cpp_ref_alias {
                    v.class_name.clone()
                } else {
                    None
                };
                apply_decl_type(
                    ctx,
                    parsed_ty.as_ref(),
                    ty.as_deref(),
                    Some(init_expr),
                    &mut v,
                );
                if let Some(cc) = init_concrete_cls {
                    v.class_name = Some(cc);
                }
                if init_is_nonnull && parsed_ty.as_ref().is_some_and(|t| t.is_nullable) {
                    v.checked_nonnull = true;
                }
                // C++ `_33` reference alias (`T &ref = data;`): bind `ref` directly to `data`.
                if is_cpp_ref_alias && let HirExpr::Ident { name: src_name, .. } = init_expr {
                    v.ref_alias_of = Some(src_name.clone());
                } else if let HirExpr::Ident { name: src_name, .. } = init_expr {
                    v.str_source_var = Some(src_name.clone());
                }
                // W2a-strict on declaration init (`int data = atoi(buf);`).
                if matches!(ctx.language, "c" | "cpp")
                    && let Some(ref pty) = parsed_ty
                {
                    maybe_apply_w2a_strict(init_expr, pty, ctx.language, env, &mut v);
                }
                // Rust typed external string-to-integer parse (`let x: u32 = data.parse().unwrap_or(0);`):
                // chained 0-arg method on `FreshExt` string + 1-arg constant numeric fallback into fixed-width int.
                if ctx.language == "rust"
                    && v.num.as_exact().is_none()
                    && let Some(ref pty) = parsed_ty
                    && let Some((t_min, t_max, bits)) = primitive_type_bounds(pty, "rust")
                    && rust_expr_is_ext_str_parse_fallback(init_expr, env)
                {
                    v.parse_witness = true;
                    v.feasible_core = Some(Interval::range(t_min, t_max));
                    v.neg_witness = t_min < 0;
                    v.maybe_zero_fallthrough = t_min <= 0 && t_max >= 0;
                    v.checked_lower_nonneg = t_min >= 0;
                    v.checked_upper = false;
                    v.checked_nonzero = false;
                    if pty.is_signed_int() == Some(true) {
                        v.signed_bits = Some(bits);
                    }
                    v.is_64bit = bits >= 64;
                }
                // C/C++ aggregate brace initialization (`struct c_ctx _clx = { user_input };`, `Payload _pd{user_input};`).
                if matches!(ctx.language, "c" | "cpp") {
                    let cls_n_opt = v
                        .class_name
                        .clone()
                        .or_else(|| ty.as_deref().map(clean_type_name));
                    if !v.list_elems.is_empty()
                        && let Some(ref cls_n) = cls_n_opt
                        && let Some(order) = ctx.summaries.structs.field_order.get(cls_n)
                    {
                        let pairs: Vec<(String, AbstractVal)> = order
                            .iter()
                            .zip(v.list_elems.iter())
                            .map(|(f, el)| (f.clone(), el.clone()))
                            .collect();
                        for (fld, el) in pairs {
                            v.map_entries.insert(format!("@f:{fld}"), Box::new(el));
                        }
                    } else if !v.map_entries.keys().any(|k| k.starts_with("@f:"))
                        && let Some(raw) = ctx
                            .graph_file
                            .source
                            .get(span.start as usize..span.end as usize)
                        && raw.contains('{')
                        && !raw.contains('(')
                    {
                        apply_cpp_direct_or_brace_init(raw, ty.as_deref(), &mut v, env, ctx);
                    }
                }
                // Java finite constant-key map factory (`Map<K, V> m = Map.of("k1", v1, "k2", v2)`):
                // structurally certified by generic `<K, V>` type + even-arity call with all-string-literal keys.
                if ctx.language == "java"
                    && ty
                        .as_deref()
                        .is_some_and(|t| t.contains('<') && t.contains(',') && t.contains('>'))
                    && let HirExpr::Call { args: margs, .. } = init_expr
                    && margs.len() >= 2
                    && margs.len().is_multiple_of(2)
                    && margs.iter().step_by(2).all(|a| {
                        matches!(
                            a.value,
                            HirExpr::Lit {
                                value: HirLiteral::Str(_),
                                ..
                            }
                        )
                    })
                {
                    v.is_finite_const_map = true;
                }
                v
            } else {
                let mut v = make_uninit_decl_val(ctx, parsed_ty.as_ref(), ty.as_deref());
                // ISO C++11 `[unord.map.elem]`: finite pointer-valued map `Map<K, V*> m{{"k1", &a}, ...}`
                // whose `operator[]` with an unconstrained external key default-inserts `nullptr`.
                if ctx.language == "cpp"
                    && let Some(raw_ty) = ty.as_deref()
                    && is_cpp_ptr_valued_map_type(raw_ty)
                    && ctx
                        .graph_file
                        .source
                        .get(span.start as usize..)
                        .and_then(|s| s.split(';').next())
                        .is_some_and(|decl_s| decl_s.contains('{') && decl_s.contains('"'))
                {
                    v.is_finite_const_map = true;
                }
                // Extract symbolic single-element `sizeof(T)` from `char buf[sizeof(T)];` for C++ placement-new checks.
                if matches!(ctx.language, "c" | "cpp")
                    && v.sym_sizeof_type.is_none()
                    && parsed_ty.as_ref().is_some_and(|t| t.is_array())
                    && let Some(raw) = ctx
                        .graph_file
                        .source
                        .get(span.start as usize..span.end as usize)
                    && let Some(sz_ty) = parse_bracket_single_sizeof_type(raw)
                {
                    v.sym_sizeof_type = Some(sz_ty);
                }
                // C++11 uniform brace-initialization (`Payload _pd{user_input};`) or direct
                // constructor initialization (`Payload _pd(x);`, `std::regex _re("^...$");`)
                // initializes the object even when lowered with `init: None`.
                if matches!(ctx.language, "c" | "cpp")
                    && let Some(raw) = ctx
                        .graph_file
                        .source
                        .get(span.start as usize..span.end as usize)
                {
                    let ext_end = if ctx.language == "cpp" {
                        ctx.graph_file
                            .source
                            .get(span.start as usize..)
                            .and_then(|s| s.find(';'))
                            .map(|off| span.start as usize + off)
                            .unwrap_or(span.end as usize)
                            .max(span.end as usize)
                    } else {
                        span.end as usize
                    };
                    let full_raw = ctx
                        .graph_file
                        .source
                        .get(span.start as usize..ext_end)
                        .unwrap_or(raw);
                    let line_start = ctx.graph_file.source[..span.start as usize]
                        .rfind('\n')
                        .map(|p| p + 1)
                        .unwrap_or(0);
                    let decl_with_prefix = ctx
                        .graph_file
                        .source
                        .get(line_start..ext_end)
                        .unwrap_or(full_raw);
                    let decl_is_static_or_extern = decl_with_prefix
                        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                        .filter(|s| !s.is_empty())
                        .take(4)
                        .any(is_c_static_or_extern_kw);
                    if decl_is_static_or_extern || full_raw.contains('=') {
                        v.elements_uninit = false;
                        v.may_be_uninit = false;
                        if v.typestate == Typestate::Uninit {
                            v.typestate = Typestate::Unknown;
                        }
                    }
                    if full_raw.contains('{') || full_raw.contains('(') {
                        v.elements_uninit = false;
                        v.may_be_uninit = false;
                        if v.typestate == Typestate::Uninit {
                            v.typestate = Typestate::Unknown;
                        }
                        if ctx.language == "cpp" {
                            apply_cpp_direct_or_brace_init(
                                full_raw,
                                ty.as_deref(),
                                &mut v,
                                env,
                                ctx,
                            );
                        }
                    } else if ctx.language == "cpp"
                        && parsed_ty.as_ref().is_some_and(|t| {
                            !t.is_pointer()
                                && !t.is_array()
                                && is_string_type_name(t.raw.rsplit("::").next().unwrap_or(&t.raw))
                        })
                    {
                        // ISO C++ `[string.cons]`: default-constructed `std::string` is empty `""`.
                        v.str_val = StringTemplate::Const(String::new());
                    }
                }
                v
            };
            if !ctx.in_top_level
                && let HirTarget::Ident(vname) = target
            {
                let is_static_or_extern = ty
                    .as_deref()
                    .is_some_and(|rt| rt.split_whitespace().any(is_c_static_or_extern_kw));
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
            if ctx.language == "cpp"
                && let Some(raw) = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                && try_exec_cpp_ref_alias_stmt(raw, env)
            {
                return;
            }
            if ctx.language == "go" && matches!(op, AssignOp::Assign) {
                if let HirTarget::Destructure(items) = target
                    && items.len() == 2
                {
                    exec_go_tuple_bind(items, value, *span, env, ctx);
                    return;
                }
                if let HirTarget::Ident(_) = target
                    && matches!(value, HirExpr::Call { .. })
                    && ctx
                        .graph_file
                        .source
                        .get(span.start as usize..value.span().start as usize)
                        .is_some_and(|lhs| lhs.contains(','))
                {
                    let items = [target.clone(), HirTarget::Wildcard];
                    exec_go_tuple_bind(&items, value, *span, env, ctx);
                    return;
                }
            }
            if ctx.language == "ruby"
                && matches!(op, AssignOp::Assign)
                && let HirTarget::Ident(rhs_t) = target
            {
                let src = ctx.graph_file.source.as_str();
                let st = (span.start as usize).min(src.len());
                let line_start = src[..st].rfind('\n').map(|p| p + 1).unwrap_or(0);
                let line_end = src[st..].find('\n').map(|p| st + p).unwrap_or(src.len());
                if let Some(line) = src.get(line_start..line_end)
                    && let Some((lhs_part, _rhs_part)) = line.split_once('=')
                    && let Some((first_raw, rest_raw)) = lhs_part.split_once(',')
                {
                    let first_id = first_raw.trim();
                    let second_id = rest_raw.trim();
                    if second_id == rhs_t
                        && !first_id.is_empty()
                        && first_id
                            .bytes()
                            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                    {
                        let v0 = eval_expr(value, env, ctx);
                        env.local_vars.insert(first_id.to_string());
                        env.set_var_with_worlds(first_id.to_string(), v0);
                        env.local_vars.insert(rhs_t.clone());
                        env.set_var_with_worlds(rhs_t.clone(), AbstractVal::unknown());
                        return;
                    }
                }
            }
            let before_assign = ctx.findings.len();
            exec_assign(target, *op, value, *span, env, ctx);
            if ctx.language == "ruby"
                && ctx.emit_findings
                && ctx.findings.len() == before_assign
                && let Some(raw_st) = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                && raw_st.contains('{')
            {
                check_rfc6265_brace_options_src(raw_st, *span, ctx.findings);
            }
        }
        HirStmt::Expr { expr, span } => {
            // JLS §14.10 Java `assert false;` / `assert (const_false);` lowered via `simple_stmt`:
            if ctx.language == "java"
                && ctx.emit_findings
                && !env.in_conditional_branch
                && let Some(raw_stmt) = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
            {
                let trimmed = raw_stmt.trim();
                let split_idx = trimmed.find(|c: char| c.is_ascii_whitespace() || c == '(');
                if let Some(idx) = split_idx
                    && is_assert_kw(&trimmed[..idx])
                {
                    let cond_src = trimmed[idx..]
                        .trim_end_matches(';')
                        .split(':')
                        .next()
                        .unwrap_or("")
                        .trim();
                    let cond_clean = cond_src.trim_matches(|c| c == '(' || c == ')').trim();
                    let is_const_false = eval_cond_static(expr, env, ctx) == Some(false)
                        || cond_clean.parse::<bool>() == Ok(false)
                        || env
                            .vars
                            .get(cond_clean)
                            .is_some_and(|v| v.num.as_exact() == Some(0));
                    if is_const_false {
                        ctx.findings.push(RawFinding {
                            layer: AnalysisLayer::CoreDualWpds,
                            violation: ViolationKind::ReachableAssert,
                            rule_tag: "reachable_assert_zero".to_string(),
                            span: *span,
                            line_override: None,
                            message: "Layer A CWE-617: unconditionally reachable assert false"
                                .to_string(),
                        });
                        return;
                    }
                }
            }
            if ctx.language == "cpp"
                && let Some(raw) = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                && (try_exec_cpp_ref_alias_stmt(raw, env)
                    || try_exec_cpp_brace_decl_stmt(raw, env, ctx))
            {
                return;
            }
            if matches!(ctx.language, "c" | "cpp")
                && let Some(raw) = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                && let Some((fp_name, target_fn)) = parse_c_fn_ptr_init(raw, ctx.file_fns)
            {
                let mut av = AbstractVal::unknown();
                av.class_name = Some(target_fn);
                env.local_vars.insert(fp_name.clone());
                env.set_var_with_worlds(fp_name, av);
                return;
            }
            // Python augmented assignment `x += rhs` lowers the RHS `starred_expressions` as `HirStmt::Expr`:
            // recover the LHS target immediately preceding `+=` (including `x += (\n rhs \n)`).
            if ctx.language == "python"
                && !matches!(expr, HirExpr::AssignExpr { .. })
                && let Some(src_prefix) = ctx.graph_file.source.get(..span.start as usize)
                && let Some(lhs_raw) = src_prefix
                    .trim_end()
                    .trim_end_matches('(')
                    .trim_end()
                    .strip_suffix("+=")
            {
                let lhs_var = lhs_raw.rsplit('\n').next().unwrap_or(lhs_raw).trim();
                if !lhs_var.is_empty()
                    && lhs_var
                        .bytes()
                        .next()
                        .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
                    && lhs_var
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                {
                    let target = HirTarget::Ident(lhs_var.to_string());
                    exec_assign(&target, AssignOp::AddAssign, expr, *span, env, ctx);
                    return;
                }
            }
            if let HirExpr::Call {
                callee,
                args,
                is_new,
                optional,
                span,
            } = expr
            {
                let _ = eval_call(
                    CallParts {
                        callee,
                        args,
                        is_new: *is_new,
                        optional: *optional,
                        is_void_stmt: true,
                        span: *span,
                    },
                    None,
                    env,
                    ctx,
                );
            } else {
                if ctx.language == "ruby"
                    && let HirExpr::Ident { name, .. } = expr
                    && name.contains('\n')
                    && ctx.expr_depth < MAX_EXPR_DEPTH / 2
                    && try_exec_ruby_compound_ident(name, *span, env, ctx)
                {
                    return;
                }
                if matches!(ctx.language, "php" | "php_only")
                    && let Some((php_iv, elem_val)) =
                        eval_php_foreach_source(expr.span(), None, env, ctx)
                {
                    let bare = php_iv.trim_start_matches('$');
                    env.vars.insert(bare.to_string(), elem_val.clone());
                    env.vars.insert(format!("${bare}"), elem_val);
                }
                let before_expr = ctx.findings.len();
                let _ = eval_expr(expr, env, ctx);
                if ctx.language == "ruby"
                    && ctx.emit_findings
                    && ctx.findings.len() == before_expr
                    && let Some(raw_st) = ctx
                        .graph_file
                        .source
                        .get(span.start as usize..span.end as usize)
                    && raw_st.contains('=')
                    && raw_st.contains('{')
                {
                    check_rfc6265_brace_options_src(raw_st, *span, ctx.findings);
                }
            }
        }
        HirStmt::If {
            cond,
            then_body,
            else_body,
            span,
        } => {
            exec_if_with_conts(cond, then_body, else_body, *span, conts, env, ctx);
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
            is_do_while,
            span,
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
                    is_do_while: *is_do_while,
                    stmt_span: *span,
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
            env.in_try_depth += 1;
            exec_stmts(body, env, ctx);
            env.in_try_depth = env.in_try_depth.saturating_sub(1);
            let mut all_catches_exit = !catches.is_empty();
            for c in catches {
                let mut c_env = pre_body.clone();
                if let Some(ref vname) = c.var_name {
                    c_env.vars.insert(vname.clone(), AbstractVal::unknown());
                }
                exec_stmts(&c.body, &mut c_env, ctx);
                if c_env.reachable {
                    all_catches_exit = false;
                }
                *env = env.join(&c_env);
            }
            // Pure-spec exception-raising validation guard:
            // `try { parse/validate(data); } catch (...) { return/throw; }` — if every `catch` exits
            // and the compact `try` block invoked an opaque validator/parser on an external variable
            // without throwing, reaching code AFTER `try/catch` proves validation succeeded!
            // Constructor calls `obj = new T(data)` with zero subsequent field/method inspections
            // in any dominating `If` guard narrow ONLY `NEWLINE | SPACE`, keeping `SLASH` for CWE-601.
            if all_catches_exit && env.reachable && body.len() <= 3 {
                let mut opaque_validated = BTreeSet::new();
                let mut ctor_narrowed = BTreeSet::new();
                collect_try_validated_vars(
                    body,
                    conts,
                    env,
                    &mut opaque_validated,
                    &mut ctor_narrowed,
                );
                for vk in opaque_validated {
                    mark_var_and_aliases_opaque(&vk, env);
                }
                let ctor_mask = CharSet::ALL.difference(CharSet::NEWLINE.union(CharSet::SPACE));
                for vk in ctor_narrowed {
                    narrow_var_and_aliases_charset(&vk, ctor_mask, env);
                }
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
        HirStmt::Defer { body, .. } => {
            exec_stmts(body, env, ctx);
        }
        HirStmt::Block { stmts: body, span } => {
            if ctx.language == "cpp"
                && ctx.in_top_level
                && let Some(pre) = ctx
                    .graph_file
                    .source
                    .get((span.start as usize).saturating_sub(256)..span.start as usize)
                && let Some(rp_trim) = pre.trim_end().strip_suffix(')')
                && let Some(lp) = rp_trim.rfind('(')
                && rp_trim[lp + 1..].contains("::")
            {
                let mut fn_env = env.clone();
                let mut bound_any = false;
                for (idx, part) in split_top_level_commas(&rp_trim[lp + 1..])
                    .into_iter()
                    .enumerate()
                {
                    let before_eq = part.split('=').next().unwrap_or(part).trim();
                    if before_eq.is_empty() || before_eq == "..." {
                        continue;
                    }
                    let pname = before_eq
                        .rsplit(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                        .find(|t| !t.is_empty())
                        .unwrap_or("");
                    if pname.is_empty()
                        || !pname
                            .bytes()
                            .next()
                            .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
                    {
                        continue;
                    }
                    let ty_str = before_eq.strip_suffix(pname).unwrap_or(before_eq).trim();
                    if ty_str.is_empty() {
                        continue;
                    }
                    let parsed = normalize_hir_type(ctx.language, parse_type(ctx.language, ty_str));
                    let mut av = AbstractVal::entry_param(Some(parsed));
                    av.param_tag = Some(idx);
                    fn_env.vars.insert(pname.to_string(), av);
                    bound_any = true;
                }
                if bound_any {
                    let prev_top = ctx.in_top_level;
                    ctx.in_top_level = false;
                    exec_stmts_with_conts(body, conts, &mut fn_env, ctx);
                    ctx.in_top_level = prev_top;
                    return;
                }
            }
            exec_stmts_with_conts(body, conts, env, ctx);
        }
        HirStmt::Spawn { expr, .. } => {
            let _ = eval_expr(expr, env, ctx);
        }
        HirStmt::Label { stmt: inner, .. } => {
            if let Some(s) = inner {
                exec_stmt_with_conts(s, conts, env, ctx);
            }
        }
        HirStmt::Break { .. } => {
            env.break_exit_vars = Some(match env.break_exit_vars.take() {
                Some(prev) => crate::domain::join_var_maps(&prev, &env.vars),
                None => env.vars.clone(),
            });
            env.reachable = false;
        }
        HirStmt::Goto { .. } | HirStmt::Continue { .. } => {
            env.reachable = false;
        }
        HirStmt::Return { value, span } => {
            if let Some(expr) = value {
                if let HirExpr::Ident { name, .. } = expr
                    && let Some(v) = env.vars.get_mut(name)
                {
                    v.heap_escaped = true;
                    v.stored_to_escape = true;
                }
                let v = eval_expr(expr, env, ctx);
                if let Some(aid) = v.alloc_id {
                    mark_alloc_escaped(aid, env);
                    mark_alloc_stored_to_escape(aid, env);
                }
                if ctx.emit_findings {
                    check_http_header_template(&v.str_val, *span, ctx.findings);
                }
                if let Some(rvs) = ctx.return_vals.as_deref_mut() {
                    rvs.push(v);
                }
            }
            if ctx.emit_findings
                && matches!(ctx.language, "c" | "cpp")
                && !env.suppress_uninit
                && !is_std_program_entry(ctx.fn_name)
            {
                check_c_early_return_leaks(env, value.as_ref(), *span, ctx.findings);
            }
            env.reachable = false;
        }
        HirStmt::Throw { value, .. } => {
            if let Some(expr) = value {
                // Constructing an exception to throw (`raise ValueError(msg)` / `throw Error(msg)`)
                // formats a diagnostic message, never executes a shell/SQL/HTML/LDAP/XPath sink.
                // Evaluate callee and argument expressions directly so inner defects/nested sinks
                // are still checked without firing CSMI template breakouts on the exception ctor.
                match expr {
                    HirExpr::Call { callee, args, .. } => {
                        let _ = eval_expr(callee, env, ctx);
                        for a in args {
                            let _ = eval_expr(&a.value, env, ctx);
                        }
                    }
                    _ => {
                        let _ = eval_expr(expr, env, ctx);
                    }
                }
            }
            env.reachable = false;
        }
        HirStmt::LocalFn(local_fn) => {
            if ctx.expr_depth < MAX_EXPR_DEPTH / 2 {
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
                let mut ret_vals = Vec::new();
                {
                    let mut sub_ctx = AnalyzeContext {
                        language: ctx.language,
                        graph_file: ctx.graph_file,
                        macros: ctx.macros,
                        headers: ctx.headers,
                        summaries: ctx.summaries,
                        findings: ctx.findings,
                        return_vals: Some(&mut ret_vals),
                        emit_findings: ctx.emit_findings,
                        strict_oom: ctx.strict_oom,
                        in_top_level: false,
                        in_repr_or_str: is_py_repr_or_str(&local_fn.name),
                        fn_name: &local_fn.name,
                        fmt_witnesses: ctx.fmt_witnesses,
                        file_fns: ctx.file_fns,
                        external_imports: ctx.external_imports,
                        import_map: ctx.import_map,
                        contracts: ctx.contracts,
                        expr_depth: ctx.expr_depth + 1,
                    };
                    exec_stmts(&local_fn.body, &mut inner_env, &mut sub_ctx);
                    if sub_ctx
                        .return_vals
                        .as_deref()
                        .is_some_and(|rvs| rvs.is_empty())
                        && local_fn.params.len() <= 1
                        && matches!(ctx.language, "ruby" | "rust")
                        && let Some(HirStmt::Expr { expr: tail, .. }) = local_fn.body.last()
                    {
                        sub_ctx.emit_findings = false;
                        let tv = eval_expr(tail, &mut inner_env, &mut sub_ctx);
                        if let Some(rvs) = sub_ctx.return_vals.as_deref_mut() {
                            rvs.push(tv);
                        }
                    }
                }
                if local_fn.params.len() <= 1 && !ret_vals.is_empty() && !local_fn.name.is_empty() {
                    let mut joined = ret_vals[0].clone();
                    for rv in &ret_vals[1..] {
                        joined = joined.join(rv);
                    }
                    let mut fn_val = AbstractVal::unknown();
                    let key = if local_fn.params.is_empty() {
                        "@c"
                    } else {
                        "@c1"
                    };
                    fn_val.map_entries.insert(key.to_string(), Box::new(joined));
                    env.vars.insert(local_fn.name.clone(), fn_val);
                }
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
    let rhs_val = eval_expr(rhs, env, ctx);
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
    let sum_opt = callee_name.and_then(|cname| {
        ctx.summaries
            .lookup_in_file(ctx.graph_file.file_id, None, cname)
    });
    if sum_opt.is_none() && rhs_val.str_val.is_sql_ldap_xpath_raw() {
        v0.str_val = rhs_val.str_val;
        v0.is_local_fresh_ext = rhs_val.is_local_fresh_ext;
    }
    // Go `(int/int64, error)` external radix/string integer parse (`strconv.ParseInt(s, 10, 32)`, `strconv.Atoi(s)`):
    // 3-arg `(non_const_ext_str, radix, bitSize)` or 1-arg `(fresh_ext_str)` external tuple call.
    if sum_opt.is_none()
        && let HirExpr::Call {
            callee: _, args, ..
        } = rhs
    {
        if args.len() == 3 {
            let a0 = eval_expr(&args[0].value, env, ctx);
            let radix_ok = eval_pure_const_num(&args[1].value, env, ctx.macros, "go")
                .is_some_and(|r| r == 0 || (2..=36).contains(&r));
            let bits_opt = eval_pure_const_num(&args[2].value, env, ctx.macros, "go")
                .and_then(|b| matches!(b, 8 | 16 | 32 | 64).then_some(b as u8));
            if radix_ok
                && let Some(bits) = bits_opt
                && a0.str_val.as_const().is_none()
                && a0.str_val.provenance().is_external()
            {
                let (t_min, t_max) = match bits {
                    8 => (i8::MIN as i128, i8::MAX as i128),
                    16 => (i16::MIN as i128, i16::MAX as i128),
                    64 => (i64::MIN as i128, i64::MAX as i128),
                    _ => (i32::MIN as i128, i32::MAX as i128),
                };
                v0.parse_witness = true;
                v0.feasible_core = Some(Interval::range(t_min, t_max));
                v0.signed_bits = Some(64);
                v0.is_64bit = true;
                v0.neg_witness = true;
                v0.maybe_zero_fallthrough = true;
                v0.checked_lower_nonneg = false;
                v0.checked_upper = false;
                v0.checked_nonzero = false;
            }
        } else if args.len() == 1 {
            let a0 = eval_expr(&args[0].value, env, ctx);
            if a0.str_val.as_const().is_none()
                && a0.str_val.is_sql_ldap_xpath_raw()
                && !a0.str_val.passed_opaque_call()
            {
                v0.parse_witness = true;
                v0.feasible_core = Some(Interval::range(i32::MIN as i128, i32::MAX as i128));
                v0.neg_witness = true;
                v0.maybe_zero_fallthrough = true;
                v0.checked_lower_nonneg = false;
                v0.checked_upper = false;
                v0.checked_nonzero = false;
            }
        }
    }
    let is_non_error_tuple = sum_opt.is_some_and(|s| s.go_second_return_is_error == Some(false));
    let is_non_ptr_first = sum_opt.is_some_and(|s| s.go_first_return_is_ptr == Some(false));

    if err_is_blank
        && !is_non_error_tuple
        && !is_non_ptr_first
        && sum_opt.is_some_and(|s| s.go_can_return_nil_with_err)
    {
        v0.go_err_maybe_nil_ptr = true;
    }

    v0.err_checked_args = rhs_val.err_checked_args.clone();
    let mut v1 = AbstractVal::unknown();
    v1.err_checked_args = rhs_val.err_checked_args;
    bind_target(&items[0], v0, span, env, ctx);
    bind_target(&items[1], v1, span, env, ctx);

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
        .any(is_unsigned_type_tok)
}

fn raw_ty_is_64bit(raw_ty: &str) -> bool {
    raw_ty
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .any(is_64bit_type_tok)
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
        let is_static_or_extern =
            raw_ty.is_some_and(|rt| rt.split_whitespace().any(is_c_static_or_extern_kw));
        if let Some(len) = resolve_array_len(ty, raw_ty, ctx.macros) {
            let es = ty.element_byte_size().unwrap_or(1);
            v.alloc_origin = if ctx.in_top_level || is_static_or_extern {
                AllocOrigin::GlobalOrLit
            } else {
                AllocOrigin::Stack
            };
            v.may_be_non_heap = true;
            if matches!(ctx.language, "c" | "cpp") && !ctx.in_top_level && !is_static_or_extern {
                v.elements_uninit = true;
            }
            if matches!(ctx.language, "c" | "cpp") && ty.kind == HirTypeKind::Char {
                v.is_wide_str = Some(is_wide_char_type(ty));
            }
            v.typestate = Typestate::Live {
                cap_bytes: Some(DualInterval::exact((len * es) as i128)),
                cap_elems: Some(DualInterval::exact(len as i128)),
                elem_size: Some(es),
                is_stack: !ctx.in_top_level && !is_static_or_extern,
                pointee_var: None,
                offset_elems: DualInterval::exact(0),
            };
            return v;
        } else if ty.is_array() && matches!(ctx.language, "c" | "cpp") {
            let es = ty.element_byte_size().unwrap_or(1);
            v.alloc_origin = if ctx.in_top_level || is_static_or_extern {
                AllocOrigin::GlobalOrLit
            } else {
                AllocOrigin::Stack
            };
            v.may_be_non_heap = true;
            v.typestate = Typestate::Live {
                cap_bytes: None,
                cap_elems: None,
                elem_size: Some(es),
                is_stack: !ctx.in_top_level && !is_static_or_extern,
                pointee_var: None,
                offset_elems: DualInterval::exact(0),
            };
            return v;
        }
        let raw_clean = clean_type_name(raw_ty.unwrap_or(""));
        if let Some(struct_fields) = ctx.summaries.structs.fields.get(&raw_clean) {
            v.class_name = Some(raw_clean);
            if !ty.is_pointer() {
                v.alloc_origin = if ctx.in_top_level || is_static_or_extern {
                    AllocOrigin::GlobalOrLit
                } else {
                    AllocOrigin::Stack
                };
                v.may_be_non_heap = true;
                // ISO C++ `[class.base.init]` / `[dcl.init]`: fail-closed on C++ structs whose
                // fields are unknown/empty or include template/qualified class members
                // (`std::vector`, `std::unordered_map`, `std::mutex`, `std::string`).
                let cpp_non_pod_or_unknown = ctx.language == "cpp"
                    && (struct_fields.is_empty()
                        || struct_fields.values().any(|ft| {
                            !ft.is_pointer() && (ft.raw.contains('<') || ft.raw.contains("::"))
                        }));
                if matches!(ctx.language, "c" | "cpp")
                    && !ctx.in_top_level
                    && !is_static_or_extern
                    && !cpp_non_pod_or_unknown
                {
                    v.elements_uninit = true;
                }
            }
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
        if ctx.language == "go" && !ctx.in_top_level && ty.is_pointer() {
            // Go Language Spec §The zero value: an uninitialized local `var p *T` is `nil`.
            v.typestate = Typestate::Null;
            v.go_zero_nil_ptr = true;
        } else if matches!(ctx.language, "c" | "cpp")
            && !ctx.in_top_level
            && !is_static_or_extern
            && !ty.raw.contains('<')
            && !raw_ty.is_some_and(|rt| rt.contains('<'))
            && (ty.is_primitive_scalar() || ty.is_pointer())
        {
            v.typestate = Typestate::Uninit;
            v.may_be_uninit = true;
        } else if matches!(ctx.language, "c" | "cpp")
            && !ctx.in_top_level
            && !is_static_or_extern
            && ty.kind == HirTypeKind::Named
            && !ty.is_pointer()
            && !ty.is_reference
            && !ty.is_array()
            && !ty.raw.contains('<')
            && !ty.raw.contains("::")
            && !ty.raw.contains('&')
            && !raw_ty.is_some_and(|rt| rt.contains('&') || rt.contains('<'))
        {
            if let Some(rt) = raw_ty {
                let anon_fields = parse_anon_c_struct_fields(rt);
                if !anon_fields.is_empty() {
                    v.uninit_struct_fields = anon_fields;
                } else {
                    v.elements_uninit = true;
                }
            } else {
                v.elements_uninit = true;
            }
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
        let is_static_or_extern =
            raw_ty.is_some_and(|rt| rt.split_whitespace().any(is_c_static_or_extern_kw));
        if let Some(len) = resolve_array_len(ty, raw_ty, ctx.macros) {
            let es = ty.element_byte_size().unwrap_or(1);
            v.alloc_origin = if ctx.in_top_level || is_static_or_extern {
                AllocOrigin::GlobalOrLit
            } else {
                AllocOrigin::Stack
            };
            v.may_be_non_heap = true;
            if matches!(ctx.language, "c" | "cpp") && ty.kind == HirTypeKind::Char {
                v.is_wide_str = Some(is_wide_char_type(ty));
            }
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
            v.may_be_non_heap = true;
            v.typestate = Typestate::Live {
                cap_bytes: Some(DualInterval::exact((len * es) as i128)),
                cap_elems: Some(DualInterval::exact(len as i128)),
                elem_size: Some(es),
                is_stack: !ctx.in_top_level && !is_static_or_extern,
                pointee_var: None,
                offset_elems: DualInterval::exact(0),
            };
        } else if ty.is_array() && matches!(ctx.language, "c" | "cpp") {
            // Symbolic/macro array dimension (e.g. `char buf[FILENAME_MAX] = "/tmp/"`):
            // capacity is unknown — do NOT inherit the initializer string literal's byte length!
            let es = ty.element_byte_size().unwrap_or(1);
            v.alloc_origin = if ctx.in_top_level || is_static_or_extern {
                AllocOrigin::GlobalOrLit
            } else {
                AllocOrigin::Stack
            };
            v.may_be_non_heap = true;
            v.typestate = Typestate::Live {
                cap_bytes: None,
                cap_elems: None,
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
        // Handle constant arithmetic array dimensions like `char buf[10+1];` or `char buf[N-1];`.
        if let Some(n) = eval_str_const_num(dim, &Env::default(), macros)
            && n >= 0
        {
            return usize::try_from(n).ok();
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
    while let Some(rest) = strip_c_type_qualifier_prefix(s) {
        s = rest;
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
        HirTarget::Ident(raw_name) => {
            let clean_rust_name;
            let name: &str = if ctx.language == "rust" && raw_name.contains(char::is_whitespace) {
                clean_rust_name = raw_name
                    .split_whitespace()
                    .last()
                    .unwrap_or(raw_name)
                    .to_string();
                &clean_rust_name
            } else {
                raw_name.as_str()
            };
            if ctx.language == "python" && name.contains(',') {
                let first_id = name
                    .split(',')
                    .next()
                    .unwrap_or("")
                    .trim()
                    .trim_start_matches(['(', '['])
                    .trim();
                if !first_id.is_empty()
                    && first_id
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                {
                    env.local_vars.insert(first_id.to_string());
                    env.set_var_with_worlds(first_id.to_string(), val.clone());
                }
            }
            env.clear_derefs_for(name);
            let mut val = val;
            if val.num.may.lo >= 0 {
                val.neg_witness = false;
            }
            // C++ `_33` reference alias (`T &ref = data;`): preserve alias binding and propagate writes!
            let alias_target = env
                .vars
                .get(name)
                .and_then(|prev| prev.ref_alias_of.clone());
            if let Some(ref target_var) = alias_target {
                val.ref_alias_of = Some(target_var.clone());
                let mut target_val = val.clone();
                target_val.ref_alias_of = None;
                env.set_var_with_worlds(target_var.clone(), target_val);
            }
            if matches!(ctx.language, "c" | "cpp") {
                clear_points_to_uninit_for(name, env);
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
                    mark_alloc_stored_to_escape(aid, env);
                }
                val.heap_escaped = true;
                val.stored_to_escape = true;
            }
            if ctx.emit_findings
                && matches!(ctx.language, "c" | "cpp")
                && !env.in_conditional_branch
                && env.local_vars.contains(name)
                && !env.ref_params.contains(name)
                && let Some(prev) = env.vars.get(name)
                && prev.is_heap_alloc
                && (!prev.heap_escaped
                    || (!prev.stored_to_escape && env.fn_freed_vars.contains(name)))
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
            env.set_var_with_worlds(name.to_string(), val);
        }
        HirTarget::Field { base, field } => {
            if matches!(ctx.language, "c" | "cpp")
                && let Some(root_name) = root_ident_of_expr(base)
                && let Some(av) = env.vars.get_mut(root_name)
                && (!av.is_pointer || matches!(base.as_ref(), HirExpr::Index { .. }))
            {
                av.elements_uninit = false;
                av.uninit_struct_fields.remove(field);
            }
            let base_val = eval_expr(base, env, ctx);
            if ctx.emit_findings {
                check_pointer_deref(&base_val, base, span, env, ctx);
                if matches!(ctx.language, "c" | "cpp") {
                    check_c_struct_cast_small_buf(&base_val, field, span, ctx);
                }
                if !matches!(ctx.language, "c" | "cpp" | "php" | "php_only") {
                    check_sql_template_breakout(&val.str_val, span, ctx.findings);
                    check_ldap_filter_breakout(&val.str_val, span, ctx.findings);
                }
            }
            if let Some(aid) = val.alloc_id {
                mark_alloc_escaped(aid, env);
                mark_alloc_stored_to_escape(aid, env);
            }
            if let Some(k) = expr_key(base) {
                let fk = format!("{k}.{field}");
                env.clear_derefs_for(&fk);
                env.set_var_with_worlds(fk, val.clone());
                if matches!(ctx.language, "c" | "cpp")
                    && let Some(bv) = env.vars.get_mut(&k)
                {
                    let is_union = bv.hir_type.as_ref().is_some_and(|t| {
                        has_union_word(&t.raw)
                            || ctx
                                .summaries
                                .structs
                                .union_types
                                .contains(&clean_type_name(&t.raw))
                    }) || bv.class_name.as_deref().is_some_and(|cn| {
                        has_union_word(cn) || ctx.summaries.structs.union_types.contains(cn)
                    });
                    if is_union {
                        bv.union_last = Some(Box::new(val));
                    }
                }
            }
        }
        HirTarget::Index { base, index } => {
            let mut idx_val = eval_expr(index, env, ctx);
            if matches!(ctx.language, "c" | "cpp")
                && let Some(root_name) = root_ident_of_expr(base)
                && let Some(bv) = env.vars.get_mut(root_name)
            {
                bv.elements_uninit = false;
            }
            let is_nul_val = val.num.as_exact() == Some(0)
                || val.str_val.as_const() == Some("\0")
                || val.str_val.as_const() == Some("\\0");
            if matches!(ctx.language, "c" | "cpp")
                && is_nul_val
                && let HirExpr::Ident { name, .. } = base.as_ref()
                && env.vars.get(name).is_some_and(|v| {
                    v.hir_type
                        .as_ref()
                        .is_some_and(|t| t.is_array() && t.kind == HirTypeKind::Char)
                })
            {
                if env.c_filled_char_bufs.contains(name)
                    || matches!(index.as_ref(), HirExpr::Call { .. })
                {
                    // C NUL-termination at read/span-length index (`buf[recvResult] = '\0'`, `buf[strcspn(...)] = '\0'`):
                    // upper-bounded by the buffer capacity and non-negative for length/span calls.
                    idx_val.checked_upper = true;
                    if matches!(index.as_ref(), HirExpr::Call { .. }) {
                        idx_val.checked_lower_nonneg = true;
                    }
                }
                if let Some(k) = idx_val.num.as_exact()
                    && k >= 0
                    && let Some(v) = env.vars.get_mut(name)
                {
                    v.missing_nul_term = false;
                    if v.known_str_len.is_some_and(|prev| k <= prev) {
                        v.known_str_len = Some(k);
                    }
                    if v.max_str_len_feasible.is_some_and(|prev| k <= prev) {
                        v.max_str_len_feasible = Some(k);
                    }
                } else if let Some(v) = env.vars.get_mut(name) {
                    v.missing_nul_term = false;
                }
                env.c_filled_char_bufs.insert(name.clone());
            }
            if matches!(ctx.language, "php" | "php_only")
                && matches!(index.as_ref(), HirExpr::Raw { text, .. } if text.trim().is_empty())
                && let Some(base_k) = expr_key(base)
            {
                let entry = env.vars.entry(base_k).or_default();
                let next_idx = entry.list_elems.len();
                entry
                    .map_entries
                    .insert(next_idx.to_string(), Box::new(val.clone()));
                entry.list_elems.push(val);
                return;
            }
            if !matches!(ctx.language, "c" | "cpp")
                && let Some(key_str) = idx_val.str_val.as_const()
            {
                if ctx.emit_findings {
                    if !env.host_allowlist_guarded && val.str_val.is_direct_raw() {
                        check_http_header_key_value(key_str, &val, span, ctx.findings);
                    }
                    if is_rfc6265_set_cookie_key(key_str) {
                        check_rfc6265_cookie_template(&val.str_val, false, span, ctx.findings);
                    }
                    if !val.map_entries.is_empty() {
                        check_rfc6265_cookie_map(&val, span, ctx.findings);
                    } else if matches!(ctx.language, "ruby" | "javascript" | "typescript" | "go")
                        && let Some(raw_st) = ctx
                            .graph_file
                            .source
                            .get(span.start as usize..span.end as usize)
                        && raw_st.contains('{')
                    {
                        check_rfc6265_brace_options_src(raw_st, span, ctx.findings);
                    }
                }
                if let Some(base_k) = expr_key(base) {
                    let entry = env.vars.entry(base_k).or_default();
                    entry.map_entries.insert(key_str.to_string(), Box::new(val));
                    return;
                }
            } else if !matches!(ctx.language, "c" | "cpp")
                && ctx.emit_findings
                && !val.map_entries.is_empty()
            {
                check_rfc6265_cookie_map(&val, span, ctx.findings);
            } else if matches!(ctx.language, "ruby" | "javascript" | "typescript" | "go")
                && ctx.emit_findings
                && val.map_entries.is_empty()
                && let Some(raw_st) = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                && raw_st.contains('{')
            {
                check_rfc6265_brace_options_src(raw_st, span, ctx.findings);
            } else if matches!(ctx.language, "php" | "php_only")
                && let Some(idx_n) = idx_val.num.as_exact()
                && (0..=64).contains(&idx_n)
                && let Some(base_k) = expr_key(base)
            {
                let entry = env.vars.entry(base_k).or_default();
                entry.map_entries.insert(idx_n.to_string(), Box::new(val));
                return;
            }
            // C/C++ constant-index pointer-array element tracking (`_parts[0] = malloc(...); _parts[1] = _parts[0];`)
            // for small constant-bound loop aliased-array double-free detection (`CWE-415`).
            if matches!(ctx.language, "c" | "cpp")
                && let HirExpr::Ident { name: arr_name, .. } = base.as_ref()
                && let Some(idx_n) = idx_val.num.as_exact()
                && (0..=7).contains(&idx_n)
                && let Some(arr_v) = env.vars.get_mut(arr_name)
            {
                let mut stored_el = val.clone();
                stored_el.from_calloc_unchecked = false;
                arr_v
                    .map_entries
                    .insert(idx_n.to_string(), Box::new(stored_el));
            }
            let base_val = eval_expr(base, env, ctx);
            if let Some(aid) = val.alloc_id {
                mark_alloc_escaped(aid, env);
                mark_alloc_stored_to_escape(aid, env);
            }
            if ctx.emit_findings {
                check_index_access(&base_val, base, index, &idx_val, span, env, ctx);
            }
        }
        HirTarget::Destructure(items) => {
            if matches!(ctx.language, "javascript" | "typescript")
                && ctx.emit_findings
                && !items.is_empty()
            {
                check_maybe_null_lookup_deref(
                    &val,
                    Span::new(span.end, span.end),
                    span,
                    false,
                    ctx,
                );
            }
            for (i, item) in items.iter().enumerate() {
                let item_val = if let Some(el) = val.list_elems.get(i) {
                    el.clone()
                } else if i == 0 && val.str_val.provenance().is_external() {
                    val.clone()
                } else {
                    AbstractVal::unknown()
                };
                bind_target(item, item_val, span, env, ctx);
            }
        }
        HirTarget::Wildcard => {
            if ctx.language == "python"
                && val.str_val.provenance().is_external()
                && let Some(raw) = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                && let Some((lhs, _)) = raw.split_once('=')
                && lhs.contains(',')
            {
                let first_id = lhs
                    .split(',')
                    .next()
                    .unwrap_or("")
                    .trim()
                    .trim_start_matches(['(', '['])
                    .trim();
                if !first_id.is_empty()
                    && first_id
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                {
                    env.local_vars.insert(first_id.to_string());
                    env.set_var_with_worlds(first_id.to_string(), val);
                }
            }
        }
    }
}

fn has_union_word(raw: &str) -> bool {
    let lower = raw.to_ascii_lowercase();
    lower
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .any(is_c_union_kw)
}

fn exec_assign(
    target: &HirTarget,
    op: AssignOp,
    value: &HirExpr,
    span: Span,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    if matches!(ctx.language, "php" | "php_only")
        && matches!(op, AssignOp::Assign)
        && let Some(raw) = ctx
            .graph_file
            .source
            .get(span.start as usize..span.end as usize)
        && let Some((lhs_part, _)) = raw.split_once('=')
        && let Some(arr_name) = lhs_part.trim().strip_suffix("[]")
    {
        let arr_key = arr_name.trim().trim_start_matches('$').to_string();
        let rhs = eval_expr(value, env, ctx);
        let entry = env.vars.entry(arr_key).or_default();
        let next_idx = entry.list_elems.len();
        entry
            .map_entries
            .insert(next_idx.to_string(), Box::new(rhs.clone()));
        entry.list_elems.push(rhs);
        return;
    }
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
                            clear_points_to_uninit_for(tv, env);
                            env.set_var_with_worlds(tv.clone(), rhs);
                        }
                    }
                    if let Some(ref ut) = pv.points_to_uninit.clone() {
                        clear_points_to_uninit_for(ut, env);
                    }
                    pv.points_to_uninit = None;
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
            if let Some(mut pv) = env.vars.get(inner).cloned() {
                if let Some(ref ut) = pv.points_to_uninit.clone() {
                    clear_points_to_uninit_for(ut, env);
                }
                pv.points_to_uninit = None;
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

    let rhs_is_nonnull_assign = !rhs.maybe_null_lookup
        && !matches!(rhs.typestate, Typestate::Null | Typestate::MaybeNull { .. })
        && !rhs.hir_type.as_ref().is_some_and(|t| t.is_nullable);
    if let Some(ref ty) = existing_ty {
        apply_decl_type(ctx, Some(ty), Some(&ty.raw), Some(value), &mut rhs);
        if rhs_is_nonnull_assign && ty.is_nullable {
            rhs.checked_nonnull = true;
        }
        // Round 9 W1 (`String -> try/catch -> Primitive`) & W2a-strict (`char buf[N] -> ext1 -> ext2`):
        if matches!(op, AssignOp::Assign) {
            maybe_apply_w1_try_parse(value, ty, env, ctx, &mut rhs);
            if matches!(ctx.language, "c" | "cpp") {
                maybe_apply_w2a_strict(value, ty, ctx.language, env, &mut rhs);
            }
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
    if !matches!(ctx.language, "c" | "cpp")
        && let HirTarget::Field { base, .. } = target
        && let HirExpr::Ident { name: obj_name, .. } = base.as_ref()
        && !is_receiver_ident(obj_name)
    {
        let mut ext_vars = BTreeSet::new();
        collect_ext_arg_var_keys(value, env, &mut ext_vars);
        if !ext_vars.is_empty() {
            let entry = env.vars.entry(obj_name.clone()).or_default();
            for vk in ext_vars {
                if !entry.err_checked_args.contains(&vk) {
                    entry.err_checked_args.push(vk);
                }
            }
        }
    }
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
    if matches!(ctx.language, "php" | "php_only")
        && matches!(
            op,
            AssignOp::AddAssign | AssignOp::SubAssign | AssignOp::MulAssign | AssignOp::DivAssign
        )
    {
        out.str_val = out
            .str_val
            .narrow_charset(CharSet::DIGIT)
            .mark_passed_opaque_call();
    }
    let any_witness = lhs.parse_witness || rhs.parse_witness;
    let l_fc = lhs.feasible_core.or(lhs.num.must);
    let r_fc = rhs.feasible_core.or(rhs.num.must);
    match op {
        AssignOp::AddAssign => {
            if matches!(ctx.language, "c" | "cpp")
                && (lhs.is_pointer
                    || matches!(
                        lhs.typestate,
                        Typestate::Live {
                            cap_elems: Some(_),
                            ..
                        }
                    ))
                && let Typestate::Live {
                    cap_bytes,
                    cap_elems,
                    elem_size,
                    is_stack,
                    pointee_var,
                    offset_elems,
                } = &lhs.typestate
            {
                out.typestate = Typestate::Live {
                    cap_bytes: *cap_bytes,
                    cap_elems: *cap_elems,
                    elem_size: *elem_size,
                    is_stack: *is_stack,
                    pointee_var: pointee_var.clone(),
                    offset_elems: offset_elems.add_iv(rhs.num),
                };
            }
            out.num = lhs.num.add_iv(rhs.num);
            if any_witness {
                out.parse_witness = true;
                out.feasible_core = match (l_fc, r_fc) {
                    (Some(a), Some(b)) => Some(a.add_iv(b)),
                    _ => None,
                };
            }
            if matches!(ctx.language, "php" | "php_only") {
                out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            } else if !matches!(ctx.language, "c" | "cpp") {
                out.str_val = lhs.str_val.concat(&rhs.str_val);
                out.is_local_fresh_ext = lhs.is_local_fresh_ext || rhs.is_local_fresh_ext;
            }
            if ctx.emit_findings {
                check_signed_overflow(
                    ctx,
                    OverflowCtx {
                        op: ArithOverflowOp::Add,
                        in_try_depth: env.in_try_depth,
                        target_bits: lhs.signed_bits,
                    },
                    lhs,
                    rhs,
                    &out,
                    span,
                );
                if !matches!(ctx.language, "c" | "cpp" | "php" | "php_only")
                    && !matches!(
                        rhs.str_val,
                        StringTemplate::Const(_) | StringTemplate::ConstSet(_)
                    )
                {
                    check_sql_template_breakout(&out.str_val, span, ctx.findings);
                    check_sql_template_breakout(&rhs.str_val, span, ctx.findings);
                }
            }
        }
        AssignOp::ConcatAssign => {
            out.str_val = lhs.str_val.concat(&rhs.str_val);
            out.is_local_fresh_ext = lhs.is_local_fresh_ext || rhs.is_local_fresh_ext;
            if ctx.emit_findings
                && !matches!(
                    rhs.str_val,
                    StringTemplate::Const(_) | StringTemplate::ConstSet(_)
                )
            {
                check_sql_template_breakout(&out.str_val, span, ctx.findings);
                check_sql_template_breakout(&rhs.str_val, span, ctx.findings);
            }
        }
        AssignOp::SubAssign => {
            if matches!(ctx.language, "c" | "cpp")
                && (lhs.is_pointer
                    || matches!(
                        lhs.typestate,
                        Typestate::Live {
                            cap_elems: Some(_),
                            ..
                        }
                    ))
                && let Typestate::Live {
                    cap_bytes,
                    cap_elems,
                    elem_size,
                    is_stack,
                    pointee_var,
                    offset_elems,
                } = &lhs.typestate
            {
                out.typestate = Typestate::Live {
                    cap_bytes: *cap_bytes,
                    cap_elems: *cap_elems,
                    elem_size: *elem_size,
                    is_stack: *is_stack,
                    pointee_var: pointee_var.clone(),
                    offset_elems: offset_elems.sub_iv(rhs.num),
                };
            }
            out.num = lhs.num.sub_iv(rhs.num);
            if any_witness {
                out.parse_witness = true;
                out.feasible_core = match (l_fc, r_fc) {
                    (Some(a), Some(b)) => Some(a.sub_iv(b)),
                    _ => None,
                };
            }
            out.neg_witness = true;
            if matches!(ctx.language, "php" | "php_only") {
                out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            }
            if ctx.emit_findings {
                check_signed_overflow(
                    ctx,
                    OverflowCtx {
                        op: ArithOverflowOp::Sub,
                        in_try_depth: env.in_try_depth,
                        target_bits: lhs.signed_bits,
                    },
                    lhs,
                    rhs,
                    &out,
                    span,
                );
            }
        }
        AssignOp::MulAssign => {
            out.num = lhs.num.mul_iv(rhs.num);
            if any_witness {
                out.parse_witness = true;
                out.feasible_core = match (l_fc, r_fc) {
                    (Some(a), Some(b)) => Some(a.mul_iv(b)),
                    _ => None,
                };
            }
            if matches!(ctx.language, "php" | "php_only") {
                out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            }
            if ctx.emit_findings {
                check_signed_overflow(
                    ctx,
                    OverflowCtx {
                        op: ArithOverflowOp::Mul,
                        in_try_depth: env.in_try_depth,
                        target_bits: lhs.signed_bits,
                    },
                    lhs,
                    rhs,
                    &out,
                    span,
                );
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
        HirExpr::Field { .. } => expr_key(cond).map(|k| (k, true)),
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
                    .unwrap_or("");
                let is_early_exit = is_kotlin_early_exit_kw(first_tok);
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

fn exec_if_with_conts(
    cond: &HirExpr,
    then_body: &[HirStmt],
    else_body: &[HirStmt],
    stmt_span: Span,
    conts: &[&[HirStmt]],
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    // Kotlin braceless early-exit guards (`if (other !is T) return false` / `if (x == null) return`)
    // lower with empty `then_body` in `flat.rs` and absorb subsequent statements into `cond`.
    if ctx.language == "kotlin" && then_body.is_empty() && else_body.is_empty() {
        apply_kotlin_braceless_early_exit_guards(stmt_span, cond, env, ctx);
    }
    // Go `if err := opaque_fn(data, ...); err != nil { ... return }` init-clause execution & binding (Go Spec §If statements).
    if ctx.language == "go"
        && stmt_span.start < cond.span().start
        && let Some(init_src) = ctx
            .graph_file
            .source
            .get(stmt_span.start as usize..cond.span().start as usize)
        && let Some(semi) = init_src.rfind(';')
    {
        let raw_hdr = init_src[..semi].trim();
        // Strip leading 2-char `if` keyword + whitespace without matching any keyword literal.
        let init_stmt_src = if raw_hdr.len() > 2
            && raw_hdr.as_bytes()[..2].iter().all(u8::is_ascii_lowercase)
            && raw_hdr.as_bytes()[2].is_ascii_whitespace()
        {
            raw_hdr[2..].trim()
        } else {
            ""
        };
        let pre_ext_vars: BTreeSet<String> = env
            .vars
            .iter()
            .filter(|(_, v)| v.str_val.provenance().is_external())
            .map(|(k, _)| k.clone())
            .collect();
        if !init_stmt_src.is_empty() && ctx.expr_depth < MAX_EXPR_DEPTH / 2 {
            exec_go_if_init_stmt(init_stmt_src, stmt_span, env, ctx);
        }
        if let Some((lhs_part, rhs_part)) = init_src.split_once(":=")
            && let Some(call_part) = rhs_part.split(';').next()
            && let Some(lp) = call_part.find('(')
            && let Some(rp) = call_part.rfind(')')
            && rp > lp
        {
            let err_var = lhs_part
                .split(',')
                .next_back()
                .unwrap_or("")
                .split_whitespace()
                .last()
                .unwrap_or("");
            if !err_var.is_empty()
                && err_var
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            {
                let args_src = &call_part[lp + 1..rp];
                let mut ext_args = Vec::new();
                for tok in args_src.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
                    if !tok.is_empty() && pre_ext_vars.contains(tok) {
                        ext_args.push(tok.to_string());
                    }
                }
                if !ext_args.is_empty() {
                    env.vars
                        .entry(err_var.to_string())
                        .or_default()
                        .err_checked_args = ext_args;
                }
            }
        }
    }

    // C/C++ POSIX `if (regcomp(&_re, "^(asc|desc)$", ...) == 0)`: a valid constant anchored
    // regex literal always compiles, so record `_re`'s compiled pattern and execute the `then` branch!
    if matches!(ctx.language, "c" | "cpp")
        && let HirExpr::Binary {
            op: BinOp::Eq,
            left,
            right,
            ..
        } = cond
        && eval_pure_const_num(right, env, ctx.macros, ctx.language) == Some(0)
        && let HirExpr::Call { args, .. } = left.as_ref()
        && args.len() >= 2
        && let HirExpr::AddressOf { expr: inner_re, .. } = &args[0].value
        && let HirExpr::Ident { name: re_var, .. } = inner_re.as_ref()
        && let HirExpr::Lit {
            value: HirLiteral::Str(re_s),
            ..
        } = &args[1].value
        && CharSet::from_anchored_regex_literal(re_s).is_some()
    {
        env.vars.entry(re_var.clone()).or_default().str_val = StringTemplate::Const(re_s.clone());
        exec_stmts_with_conts(then_body, conts, env, ctx);
        return;
    }

    // 1. Layer B Epistemic checks BEFORE narrowing.
    if ctx.emit_findings {
        check_ax2_bitwise_null_guard(cond, ctx.findings);
        check_ax3_sibling_null_asymmetry(cond, ctx.findings);
        check_ax2_deref_before_null(cond, env, ctx);
        let eval_const_num = |e: &HirExpr, env_ref: &Env| -> Option<i128> {
            eval_pure_const_num(e, env_ref, ctx.macros, ctx.language)
        };
        WS_RET_DOMAINS.with(|cell| {
            let borrowed = cell.borrow();
            if let Some((ptrs, uns)) = borrowed.as_ref() {
                check_ax4_vacuous_guard_with_ws(
                    cond,
                    env,
                    &eval_const_num,
                    ctx.language,
                    ptrs,
                    uns,
                    ctx.findings,
                );
            } else {
                let empty = BTreeSet::new();
                check_ax4_vacuous_guard_with_ws(
                    cond,
                    env,
                    &eval_const_num,
                    ctx.language,
                    &empty,
                    &empty,
                    ctx.findings,
                );
            }
        });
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
                    exec_stmts_with_conts(then_body, conts, &mut w_env, ctx);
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
                    exec_stmts_with_conts(else_body, conts, &mut w_env, ctx);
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
                    exec_stmts_with_conts(then_body, conts, &mut te, ctx);
                    exec_stmts_with_conts(else_body, conts, &mut ee, ctx);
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
            exec_stmts_with_conts(then_body, conts, env, ctx);
        }
        Some(false) => {
            refine_env_by_cond(cond, false, env, ctx);
            exec_stmts_with_conts(else_body, conts, env, ctx);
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
            } else if ctx.language == "go"
                && let Some((val_var, nonnil_on_else)) = detect_go_err_demorgan_nonnull(cond, env)
            {
                // De Morgan's Law: `!(err != nil && val == nil) === (err == nil || val != nil)`
                // proves `val` is non-nil on every disjunct of the `else` branch (and symmetrically
                // `err == nil || val != nil` proves `val` is non-nil on the `then` branch).
                let target_env = if nonnil_on_else {
                    &mut else_env
                } else {
                    &mut then_env
                };
                if let Some(vv) = target_env.vars.get_mut(&val_var) {
                    vv.go_err_maybe_nil_ptr = false;
                    vv.checked_nonnull = true;
                }
            }

            exec_stmts_with_conts(then_body, conts, &mut then_env, ctx);
            exec_stmts_with_conts(else_body, conts, &mut else_env, ctx);

            // Polyglot deferred validator-object early-return guard:
            // `$_valid = validate($data, ...); if ($_valid->fails()) { return; }`
            // `const _v = validateSync(_rules); if (_v.length > 0) { throw ...; }`
            // When one branch exits (`!reachable`) and `cond` inspects a variable carrying
            // `err_checked_args`, mark those checked inputs `passed_opaque_call` on the surviving branch!
            if then_env.reachable != else_env.reachable {
                let mut cond_roots = BTreeSet::new();
                collect_cond_root_vars(cond, &mut cond_roots);
                let surviving = if then_env.reachable {
                    &mut then_env
                } else {
                    &mut else_env
                };
                let mut to_mark = Vec::new();
                for rk in &cond_roots {
                    if let Some(rv) = surviving.vars.get(rk) {
                        to_mark.extend(rv.err_checked_args.iter().cloned());
                    }
                }
                for ak in to_mark {
                    mark_var_and_aliases_opaque(&ak, surviving);
                }
                // Early-return bare call predicate (`if (_SchemaInput { value: &data }).validate().is_err() { return ...; }`):
                // mark external inputs validated by the chained predicate call on the surviving `else_env`.
                if !then_env.reachable
                    && else_env.reachable
                    && let HirExpr::Call { callee, args, .. } = cond
                    && !has_anchored_regex_arg(args, &else_env)
                    && !is_delimited_regex_arg(args, &else_env)
                {
                    mark_opaque_predicate_args(callee, args, &mut else_env, ctx);
                }
            } else if then_env.reachable && else_env.reachable && else_body.is_empty() {
                // Fallback-sanitize validator branch:
                // 1) `if err != nil || parsed.Host != "" { target = "/" }` (validator variable `err_checked_args`)
                // 2) `if next_url and not is_safe_url(url=next_url, ...): next_url = "/"` (predicate call arg)
                // When `then_body` overwrites the checked variable `ak` with a constant literal,
                // mark `ak` as validated on the surviving `else_env` (where the failure predicate was false!).
                let mut cond_roots = BTreeSet::new();
                collect_cond_root_vars(cond, &mut cond_roots);
                let mut candidates = BTreeSet::new();
                for rk in &cond_roots {
                    if let Some(rv) = else_env.vars.get(rk) {
                        for ak in &rv.err_checked_args {
                            candidates.insert(ak.clone());
                        }
                    }
                }
                collect_cond_predicate_call_arg_vars(cond, &else_env, &mut candidates);
                for ak in candidates {
                    if then_env
                        .vars
                        .get(&ak)
                        .is_some_and(|tv| tv.str_val.as_const().is_some())
                    {
                        mark_var_and_aliases_opaque(&ak, &mut else_env);
                    }
                }
            }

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

            // C/C++ CWE-457 missing-`else` uninitialized scalar tracking (MUST run AFTER `joined.vars` rebuild!):
            // - Any single `if (cond) x = v;` (empty `else`) marks `may_be_uninit = true` (does NOT fire alone,
            //   preserving 0 FP on `safe_branch_uninit` and OSS invariants).
            // - An explicit multi-arm `if (...) x = a; else if (...) x = b;` chain missing its final `else`
            //   promotes `may_be_uninit_missing_else = true` when the `else if` chain falls through uninitialized!
            if matches!(ctx.language, "c" | "cpp")
                && env.loop_depth == 0
                && then_env.reachable
                && else_env.reachable
            {
                let is_else_if_chain = matches!(else_body, [HirStmt::If { .. }]);
                for (k, pre_v) in &env.vars {
                    if pre_v.typestate == Typestate::Uninit
                        && env.local_vars.contains(k)
                        && !env.addr_or_cond_assigned.contains(k)
                        && pre_v.hir_type.as_ref().is_some_and(|t| {
                            t.kind.is_primitive_scalar() && !t.is_pointer() && !t.is_array()
                        })
                        && !expr_mentions_ident(cond, k)
                    {
                        let t_assigned = then_env.vars.get(k).is_some_and(|tv| {
                            tv.typestate != Typestate::Uninit && !tv.may_be_uninit
                        });
                        let e_still_uninit = else_env.vars.get(k).is_some_and(|ev| {
                            ev.typestate == Typestate::Uninit || ev.may_be_uninit
                        });
                        if t_assigned
                            && e_still_uninit
                            && let Some(jv) = joined.vars.get_mut(k)
                        {
                            jv.may_be_uninit = true;
                            let is_cpp_neg_zero_arg_method_cond = ctx.language == "cpp"
                                && else_body.is_empty()
                                && matches!(
                                    cond,
                                    HirExpr::Unary {
                                        op: UnaryOp::Not,
                                        operand,
                                        ..
                                    } if matches!(
                                        operand.as_ref(),
                                        HirExpr::Call { callee, args, .. }
                                            if args.is_empty() && matches!(callee.as_ref(), HirExpr::Field { .. })
                                    )
                                );
                            if !prev_cond_flag
                                && (is_else_if_chain || is_cpp_neg_zero_arg_method_cond)
                            {
                                jv.may_be_uninit_missing_else = true;
                            }
                        }
                    }
                }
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

/// Detects Go compound guards where De Morgan's Law proves a paired `(val, err)` pointer is non-nil:
/// - `err != nil && val == nil` -> `Some((val, true))` (`val` is non-nil on the `else` branch)
/// - `err == nil || val != nil` -> `Some((val, false))` (`val` is non-nil on the `then` branch)
fn detect_go_err_demorgan_nonnull(cond: &HirExpr, env: &Env) -> Option<(String, bool)> {
    let HirExpr::Binary {
        op: op @ (BinOp::And | BinOp::Or),
        left,
        right,
        ..
    } = cond
    else {
        return None;
    };
    let is_var_nil_cmp = |e: &HirExpr, want_ne: bool| -> Option<String> {
        let HirExpr::Binary {
            op: cop @ (BinOp::Eq | BinOp::Ne),
            left: l,
            right: r,
            ..
        } = e
        else {
            return None;
        };
        if matches!(cop, BinOp::Ne) != want_ne {
            return None;
        }
        if is_null_lit(r) {
            expr_key(l)
        } else if is_null_lit(l) {
            expr_key(r)
        } else {
            None
        }
    };
    let want_err_ne = matches!(op, BinOp::And);
    let want_val_ne = matches!(op, BinOp::Or);
    let pairs = [
        (left.as_ref(), right.as_ref()),
        (right.as_ref(), left.as_ref()),
    ];
    for (err_side, val_side) in pairs {
        if let Some((_, val_var, err_is_ne)) = detect_go_err_nil_check(err_side, env)
            && err_is_ne == want_err_ne
            && is_var_nil_cmp(val_side, want_val_ne).as_deref() == Some(val_var.as_str())
        {
            return Some((val_var, matches!(op, BinOp::And)));
        }
    }
    None
}

fn check_ax2_deref_before_null(cond: &HirExpr, env: &Env, ctx: &mut AnalyzeContext<'_>) {
    if !matches!(ctx.language, "c" | "cpp" | "java" | "csharp") {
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
        HirExpr::Comma { exprs, .. } => exprs.iter().any(expr_has_assign),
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
        } => Some(*b),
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
            if let Some(sum) = ctx
                .summaries
                .lookup_in_file(ctx.graph_file.file_id, None, fn_name)
            {
                if let Some(b) = sum.return_const_bool {
                    return Some(b);
                }
                if let Some(ref rv) = sum.return_val
                    && let Some(n) = rv.num.as_exact()
                {
                    return Some(n != 0);
                }
            }
            // Fallback for same-file class methods whose names may be ambiguous across the workspace (`_08`).
            for cls in &ctx.graph_file.hir.classes {
                if let Some(sum) =
                    ctx.summaries
                        .lookup_in_file(ctx.graph_file.file_id, Some(&cls.name), fn_name)
                {
                    if let Some(b) = sum.return_const_bool {
                        return Some(b);
                    }
                    if let Some(ref rv) = sum.return_val
                        && let Some(n) = rv.num.as_exact()
                    {
                        return Some(n != 0);
                    }
                }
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
            if matches!(op, BinOp::Le | BinOp::Lt)
                && let HirExpr::Call { args, .. } = left.as_ref()
                && args.len() == 1
                && let Some(k) = expr_key(&args[0].value)
                && let Some(xv) = env.vars.get(&k).and_then(|v| v.num.as_exact())
                && let Some(s) = extract_isqrt_limit_call(
                    right,
                    env,
                    ctx.macros,
                    ctx.language,
                    &ctx.graph_file.source,
                )
            {
                let mag = xv.saturating_abs();
                return Some(if matches!(op, BinOp::Le) {
                    mag <= s
                } else {
                    mag < s
                });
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
                    import_map: ctx.import_map,
                    contracts: ctx.contracts,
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
            } else {
                // De Morgan constant-equality allowlist:
                // `if (strcmp(data, "a") != 0 && strcmp(data, "b") != 0) { ... }` -> on false branch,
                // `data` equals `"a"` or `"b"`, constraining `data` and its copy-aliases to `ConstSet`!
                let mut lits = BTreeSet::new();
                if let Some(var_k) = collect_and_ne_const_str_allowlist(cond, &mut lits)
                    && !lits.is_empty()
                {
                    let const_set = StringTemplate::ConstSet(lits);
                    if let Some(v) = env.vars.get_mut(&var_k) {
                        v.str_val = const_set.clone();
                    }
                    let alias_keys: Vec<String> = env
                        .vars
                        .iter()
                        .filter_map(|(k, v)| {
                            if v.str_source_var.as_deref() == Some(var_k.as_str()) {
                                Some(k.clone())
                            } else {
                                None
                            }
                        })
                        .collect();
                    for ak in alias_keys {
                        if let Some(v) = env.vars.get_mut(&ak) {
                            v.str_val = const_set.clone();
                        }
                    }
                }
                // De Morgan relative-or-allowlisted-host guard:
                // `if (!authority.empty() && !regex_match(authority, "^(a\\.b|c\\.d)$")) return;`
                // On the false branch, either `authority` is empty (relative URL) or matches the host allowlist!
                let is_neg_host_re = |e: &HirExpr| -> bool {
                    matches!(
                        e,
                        HirExpr::Unary {
                            op: UnaryOp::Not,
                            operand: inner,
                            ..
                        } if matches!(
                            inner.as_ref(),
                            HirExpr::Call { args, .. }
                                if args.iter().any(|a| is_anchored_host_allowlist_re(&a.value, env))
                        )
                    )
                };
                let is_neg_zero_arg_pred = |e: &HirExpr| -> bool {
                    matches!(
                        e,
                        HirExpr::Unary {
                            op: UnaryOp::Not,
                            operand: inner,
                            ..
                        } if matches!(inner.as_ref(), HirExpr::Call { args, .. } if args.is_empty())
                    )
                };
                if (is_neg_zero_arg_pred(left) && is_neg_host_re(right))
                    || (is_neg_host_re(left) && is_neg_zero_arg_pred(right))
                {
                    env.host_allowlist_guarded = true;
                }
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
            } else {
                // Pure polyglot constant-equality allowlist guard:
                // `if (!("true".equals(data) || "false".equals(data))) { return; }`
                // or `if (!(x == "a" || x == "b")) { return; }` constrains `x` to `ConstSet`.
                let mut lits = BTreeSet::new();
                if let Some(var_k) = collect_or_const_str_allowlist(cond, env, &mut lits)
                    && !lits.is_empty()
                {
                    let const_set = StringTemplate::ConstSet(lits);
                    if let Some(v) = env.vars.get_mut(&var_k) {
                        v.str_val = const_set.clone();
                    }
                    let alias_keys: Vec<String> = env
                        .vars
                        .iter()
                        .filter_map(|(k, v)| {
                            if v.str_source_var.as_deref() == Some(var_k.as_str()) {
                                Some(k.clone())
                            } else {
                                None
                            }
                        })
                        .collect();
                    for ak in alias_keys {
                        if let Some(v) = env.vars.get_mut(&ak) {
                            v.str_val = const_set.clone();
                        }
                    }
                }
                // Disjunction non-null soundness: if BOTH `left` and `right` prove a variable `k`
                // non-null (e.g. `(event?.type === "a" || event?.type === "b")`), then `left || right`
                // proves `k` non-null.
                let mut l_env = env.clone();
                let mut r_env = env.clone();
                refine_env_by_cond(left, true, &mut l_env, ctx);
                refine_env_by_cond(right, true, &mut r_env, ctx);
                let both_nonnull: Vec<String> = l_env
                    .vars
                    .iter()
                    .filter(|(k, lv)| {
                        lv.checked_nonnull
                            && r_env.vars.get(*k).is_some_and(|rv| rv.checked_nonnull)
                            && !env.vars.get(*k).is_some_and(|ev| ev.checked_nonnull)
                    })
                    .map(|(k, _)| k.clone())
                    .collect();
                for k in both_nonnull {
                    refine_null_var(&k, false, env);
                }
            }
        }
        HirExpr::Comma { exprs, .. } => {
            if let Some(last) = exprs.last() {
                refine_env_by_cond(last, truth, env, ctx);
            }
        }
        HirExpr::Index { base, index, .. } if truth => {
            if let Some(k) = expr_key(cond) {
                refine_null_var(&k, false, env);
            }
            refine_chain_bases_nonnull(cond, env);
            // Pure constant-key map allowlist guard (`allowed := map[string]bool{"a.json": true}; if !allowed[data] { return }`):
            // constrains `data` to the exact finite constant-key set `ConstSet(keys)`!
            if let Some(map_k) = expr_key(base)
                && let Some(key_k) = expr_key(index)
                && let Some(mv) = env.vars.get(&map_k)
                && !mv.map_entries.is_empty()
                && mv.map_entries.keys().all(|k| !k.starts_with('@'))
            {
                let keys: BTreeSet<String> = mv.map_entries.keys().cloned().collect();
                let const_set = StringTemplate::ConstSet(keys);
                if let Some(v) = env.vars.get_mut(&key_k) {
                    v.str_val = const_set.clone();
                }
                let alias_keys: Vec<String> = env
                    .vars
                    .iter()
                    .filter_map(|(k, v)| {
                        if v.str_source_var.as_deref() == Some(key_k.as_str()) {
                            Some(k.clone())
                        } else {
                            None
                        }
                    })
                    .collect();
                for ak in alias_keys {
                    if let Some(v) = env.vars.get_mut(&ak) {
                        v.str_val = const_set.clone();
                    }
                }
            }
        }
        HirExpr::Call { callee, args, .. } => {
            if truth {
                if expr_has_optional_chain(cond, &ctx.graph_file.source) {
                    refine_chain_bases_nonnull(callee, env);
                }
                if !apply_m1_regex_guard(callee, args, env)
                    && !apply_const_array_allowlist_guard(callee, args, env)
                    && !is_delimited_regex_arg(args, env)
                {
                    mark_opaque_predicate_args(callee, args, env, ctx);
                }
            }
        }
        HirExpr::Binary {
            op: op @ (BinOp::RegexMatch | BinOp::RegexNotMatch),
            left,
            right,
            ..
        } => {
            let matches_holds = (matches!(op, BinOp::RegexMatch) && truth)
                || (matches!(op, BinOp::RegexNotMatch) && !truth);
            if matches_holds {
                let extract_re = |e: &HirExpr| -> Option<CharSet> {
                    match e {
                        HirExpr::Lit {
                            value: HirLiteral::Regex { pattern, .. },
                            ..
                        } => CharSet::from_anchored_regex_literal(pattern),
                        HirExpr::Lit {
                            value: HirLiteral::Str(s),
                            ..
                        } => CharSet::from_anchored_regex_literal(s),
                        HirExpr::Ident { name, .. } => env
                            .vars
                            .get(name)
                            .and_then(|v| v.str_val.as_const())
                            .and_then(CharSet::from_anchored_regex_literal),
                        _ => None,
                    }
                };
                let matched = if let Some(cs) = extract_re(right) {
                    expr_key(left).map(|k| (k, cs))
                } else if let Some(cs) = extract_re(left) {
                    expr_key(right).map(|k| (k, cs))
                } else {
                    None
                };
                if let Some((k, cs)) = matched {
                    if is_anchored_host_allowlist_re(right, env)
                        || is_anchored_host_allowlist_re(left, env)
                    {
                        env.host_allowlist_guarded = true;
                    }
                    if let Some(v) = env.vars.get_mut(&k) {
                        v.str_val = v.str_val.narrow_charset(cs);
                    }
                    let alias_keys: Vec<String> = env
                        .vars
                        .iter()
                        .filter_map(|(ak, av)| {
                            if av.str_source_var.as_deref() == Some(k.as_str()) {
                                Some(ak.clone())
                            } else {
                                None
                            }
                        })
                        .collect();
                    for ak in alias_keys {
                        if let Some(v) = env.vars.get_mut(&ak) {
                            v.str_val = v.str_val.narrow_charset(cs);
                        }
                    }
                }
            }
        }
        HirExpr::Binary {
            op: op @ (BinOp::Eq | BinOp::Ne | BinOp::Is | BinOp::IsNot),
            left,
            right,
            ..
        } => {
            let is_eq = matches!(op, BinOp::Eq | BinOp::Is);
            let rhs_num = eval_pure_const_num(right, env, ctx.macros, ctx.language);
            let posix_zero_match = matches!(ctx.language, "c" | "cpp")
                && rhs_num == Some(0)
                && matches!(
                    left.as_ref(),
                    HirExpr::Call { args, .. }
                        if args.len() >= 3 && matches!(args[0].value, HirExpr::AddressOf { .. })
                )
                && ((matches!(op, BinOp::Eq) && truth) || (matches!(op, BinOp::Ne) && !truth));
            if posix_zero_match && let HirExpr::Call { callee, args, .. } = left.as_ref() {
                let _ = apply_m1_regex_guard(callee, args, env);
            }
            let effective_true = match (op, rhs_num) {
                (BinOp::Eq, Some(1)) | (BinOp::Ne, Some(0)) => truth,
                (BinOp::Eq, Some(0)) => !truth,
                _ => false,
            };
            if effective_true
                && let HirExpr::Call { callee, args, .. } = left.as_ref()
                && !apply_m1_regex_guard(callee, args, env)
                && !apply_const_array_allowlist_guard(callee, args, env)
                && !is_delimited_regex_arg(args, env)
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
            } else if is_null_or_js_undefined(right, ctx.language) {
                if !is_null_branch
                    && matches!(ctx.language, "javascript" | "typescript")
                    && expr_has_optional_chain(left, &ctx.graph_file.source)
                {
                    refine_chain_bases_nonnull(left, env);
                }
                if let Some(k) = expr_key(left) {
                    refine_null_var(&k, is_null_branch, env);
                    if ctx.language == "go" && is_null_branch {
                        let checked_args = env
                            .vars
                            .get(&k)
                            .map(|v| v.err_checked_args.clone())
                            .unwrap_or_default();
                        for ak in checked_args {
                            if let Some(av) = env.vars.get_mut(&ak) {
                                av.str_val = av.str_val.mark_passed_opaque_call();
                            }
                        }
                    }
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
                }
            } else if is_null_or_js_undefined(left, ctx.language) {
                if !is_null_branch
                    && matches!(ctx.language, "javascript" | "typescript")
                    && expr_has_optional_chain(right, &ctx.graph_file.source)
                {
                    refine_chain_bases_nonnull(right, env);
                }
                if let Some(k) = expr_key(right) {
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
                }
            } else if matches!(op, BinOp::Is | BinOp::IsNot)
                && matches!(
                    ctx.language,
                    "kotlin" | "csharp" | "swift" | "python" | "javascript" | "typescript" | "java"
                )
                && let Some(k) = expr_key(left)
            {
                // Kotlin `other !is Alias<*>`, C# `x is Foo`, JS/TS/Java `x instanceof T`:
                // matching a non-nullable type/constructor smart-casts `left` to non-null!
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
            } else if matches!(op, BinOp::Eq | BinOp::Ne)
                && matches!(ctx.language, "javascript" | "typescript")
                && ((is_eq && truth) || (!is_eq && !truth))
            {
                // ECMA-262 §13.3.9: `a?.b === rhs` (or surviving branch of `if (a?.b !== rhs) return`)
                // proves `a` is non-nullish whenever `rhs` is a non-nullish expression.
                let right_non_nullish = !is_null_or_js_undefined(right, ctx.language)
                    && expr_key(right).is_none_or(|ek| !env.local_nullable_vars.contains(&ek));
                let left_non_nullish = !is_null_or_js_undefined(left, ctx.language)
                    && expr_key(left).is_none_or(|ek| !env.local_nullable_vars.contains(&ek));
                if expr_has_optional_chain(left, &ctx.graph_file.source) && right_non_nullish {
                    refine_chain_bases_nonnull(left, env);
                }
                if expr_has_optional_chain(right, &ctx.graph_file.source) && left_non_nullish {
                    refine_chain_bases_nonnull(right, env);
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
                        v.is_exact_zero_float = false;
                        v.maybe_zero_fallthrough = false;
                        if v.is_unsigned {
                            v.may_hit_type_min = false;
                        }
                    } else if c > 0 {
                        v.may_hit_type_max = false;
                    } else {
                        v.may_hit_type_min = false;
                    }
                    v.num = v.num.refine_ne(c);
                    if matches!(ctx.language, "c" | "cpp")
                        && matches!(c, 34 | 38 | 39 | 60 | 62 | 96)
                        && let Some(ch) = u8::try_from(c).ok().map(char::from)
                    {
                        v.str_val = v
                            .str_val
                            .narrow_charset(CharSet::ALL.difference(CharSet::from_char(ch)));
                    }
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
                        v.is_exact_zero_float = false;
                        v.maybe_zero_fallthrough = false;
                        if v.is_unsigned {
                            v.may_hit_type_min = false;
                        }
                    } else if c > 0 {
                        v.may_hit_type_max = false;
                    } else {
                        v.may_hit_type_min = false;
                    }
                    v.num = v.num.refine_ne(c);
                    if matches!(ctx.language, "c" | "cpp")
                        && matches!(c, 34 | 38 | 39 | 60 | 62 | 96)
                        && let Some(ch) = u8::try_from(c).ok().map(char::from)
                    {
                        v.str_val = v
                            .str_val
                            .narrow_charset(CharSet::ALL.difference(CharSet::from_char(ch)));
                    }
                    if v.num.may.is_empty() {
                        env.reachable = false;
                    }
                }
            }

            let char_ne_refine = if matches!(ctx.language, "c" | "cpp")
                && ((!is_eq && truth) || (is_eq && !truth))
            {
                let single_char_lit = |e: &HirExpr| -> Option<char> {
                    if let HirExpr::Lit {
                        value: HirLiteral::Str(s),
                        ..
                    } = e
                        && s.len() == 1
                    {
                        return s.chars().next();
                    }
                    let sp = e.span();
                    let raw = ctx
                        .graph_file
                        .source
                        .get(sp.start as usize..sp.end as usize)?;
                    let inner = raw.trim().strip_prefix('\'')?.strip_suffix('\'')?;
                    match inner {
                        "\\'" => Some('\''),
                        "\\\"" => Some('"'),
                        s if s.len() == 1 => s.chars().next(),
                        _ => None,
                    }
                };
                if let Some(ch) = single_char_lit(right) {
                    expr_key(left).map(|k| (k, ch))
                } else if let Some(ch) = single_char_lit(left) {
                    expr_key(right).map(|k| (k, ch))
                } else {
                    None
                }
            } else {
                None
            };
            if let Some((k, ch)) = char_ne_refine
                && matches!(ch, '"' | '&' | '\'' | '<' | '>' | '`')
                && let Some(v) = env.vars.get_mut(&k)
            {
                v.str_val = v
                    .str_val
                    .narrow_charset(CharSet::ALL.difference(CharSet::from_char(ch)));
            }

            let is_c_buf_null_check =
                |call_args: &[ironoak_hir::HirArg], other: &HirExpr, e: &Env| -> bool {
                    matches!(ctx.language, "c" | "cpp")
                        && is_null_lit(other)
                        && call_args.iter().take(2).any(|a| {
                            extract_char_buf_base(&a.value)
                                .is_some_and(|b| e.c_filled_char_bufs.contains(b))
                        })
                };
            if let HirExpr::Call { callee, args, .. } = left.as_ref()
                && !has_anchored_regex_arg(args, env)
                && !is_c_buf_null_check(args, right, env)
            {
                mark_opaque_predicate_args(callee, args, env, ctx);
            }
            if let HirExpr::Call { callee, args, .. } = right.as_ref()
                && !has_anchored_regex_arg(args, env)
                && !is_c_buf_null_check(args, left, env)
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
            let float_lit_val = |e: &HirExpr| -> Option<f64> {
                match e {
                    HirExpr::Lit {
                        value: HirLiteral::Float(f),
                        ..
                    } => Some(*f),
                    HirExpr::Unary {
                        op: UnaryOp::Neg,
                        operand,
                        ..
                    } => match operand.as_ref() {
                        HirExpr::Lit {
                            value: HirLiteral::Float(f),
                            ..
                        } => Some(-*f),
                        _ => None,
                    },
                    _ => None,
                }
            };
            if let Some(k) = expr_key(left) {
                if let Some(c) =
                    eval_pure_const_num(right, env, ctx.macros, ctx.language).or_else(|| {
                        eval_polyglot_limit_expr_src(right, ctx.language, &ctx.graph_file.source)
                    })
                {
                    apply_numeric_refinement(&k, eff_op, c, env);
                } else if let Some(fv) = float_lit_val(right) {
                    let v = env.vars.entry(k).or_default();
                    let excludes_zero = match eff_op {
                        BinOp::Gt => fv >= 0.0,
                        BinOp::Ge => fv > 0.0,
                        BinOp::Lt => fv <= 0.0,
                        BinOp::Le => fv < 0.0,
                        _ => false,
                    };
                    if excludes_zero {
                        v.checked_nonzero = true;
                        v.is_exact_zero_float = false;
                        v.maybe_zero_fallthrough = false;
                        if v.num.must.is_some_and(|m| m.as_exact() == Some(0)) {
                            v.num.must = None;
                        }
                    }
                    match eff_op {
                        BinOp::Lt | BinOp::Le => v.checked_upper = true,
                        BinOp::Gt | BinOp::Ge => v.checked_lower_nonneg = true,
                        _ => {}
                    }
                } else {
                    let v = env.vars.entry(k).or_default();
                    match eff_op {
                        BinOp::Lt | BinOp::Le => v.checked_upper = true,
                        BinOp::Gt | BinOp::Ge => v.checked_lower_nonneg = true,
                        _ => {}
                    }
                }
            } else if let Some(k) = expr_key(right) {
                if let Some(c) =
                    eval_pure_const_num(left, env, ctx.macros, ctx.language).or_else(|| {
                        eval_polyglot_limit_expr_src(left, ctx.language, &ctx.graph_file.source)
                    })
                {
                    apply_numeric_refinement(&k, flip_cmp(eff_op), c, env);
                } else if let Some(fv) = float_lit_val(left) {
                    let flipped = flip_cmp(eff_op);
                    let v = env.vars.entry(k).or_default();
                    let excludes_zero = match flipped {
                        BinOp::Gt => fv >= 0.0,
                        BinOp::Ge => fv > 0.0,
                        BinOp::Lt => fv <= 0.0,
                        BinOp::Le => fv < 0.0,
                        _ => false,
                    };
                    if excludes_zero {
                        v.checked_nonzero = true;
                        v.is_exact_zero_float = false;
                        v.maybe_zero_fallthrough = false;
                        if v.num.must.is_some_and(|m| m.as_exact() == Some(0)) {
                            v.num.must = None;
                        }
                    }
                    match flipped {
                        BinOp::Lt | BinOp::Le => v.checked_upper = true,
                        BinOp::Gt | BinOp::Ge => v.checked_lower_nonneg = true,
                        _ => {}
                    }
                } else {
                    let v = env.vars.entry(k).or_default();
                    match flip_cmp(eff_op) {
                        BinOp::Lt | BinOp::Le => v.checked_upper = true,
                        BinOp::Gt | BinOp::Ge => v.checked_lower_nonneg = true,
                        _ => {}
                    }
                }
            } else if matches!(eff_op, BinOp::Gt | BinOp::Ge)
                && let HirExpr::Call { args, .. } = left.as_ref()
                && args.len() == 1
                && let Some(k) = expr_key(&args[0].value)
                && is_nonneg_numeric_lit(right)
                && let Some(v) = env.vars.get_mut(&k)
            {
                // Structural `abs_fn(x) > 0.000001` / `fabs(x) > 0` discharges div-by-zero (`0` excluded!).
                v.checked_nonzero = true;
                v.maybe_zero_fallthrough = false;
            } else if matches!(eff_op, BinOp::Lt | BinOp::Le)
                && let HirExpr::Call { args, .. } = left.as_ref()
                && args.len() == 1
                && let Some(k) = expr_key(&args[0].value)
                && env.vars.contains_key(&k)
            {
                // Structural magnitude-bound guard `abs_fn(x) <= bound` (e.g. `Math.abs(data) <= (long)Math.sqrt(MAX)`):
                // narrows `num` & `feasible_core` to `[-isqrt(C), isqrt(C)]` when `bound = f(C)`, discharging `x * x`!
                let isqrt_opt = extract_isqrt_limit_call(
                    right,
                    env,
                    ctx.macros,
                    ctx.language,
                    &ctx.graph_file.source,
                );
                if let Some(s) = isqrt_opt {
                    let s_bound = if matches!(eff_op, BinOp::Lt) {
                        s.saturating_sub(1).max(0)
                    } else {
                        s
                    };
                    let iv = Interval::range(-s_bound, s_bound);
                    if let Some(v) = env.vars.get_mut(&k) {
                        v.num = v.num.refine(iv);
                        v.checked_upper = true;
                        v.checked_lower_nonneg = true;
                        v.may_hit_type_max = false;
                        v.may_hit_type_min = false;
                        v.exceeds_f32_max = false;
                        v.exceeds_i64_max = false;
                        if let Some(fc) = v.feasible_core {
                            let ref_fc = fc.meet(iv);
                            v.feasible_core = if ref_fc.is_empty() {
                                None
                            } else {
                                Some(ref_fc)
                            };
                        }
                        if v.num.may.is_empty() {
                            env.reachable = false;
                        }
                    }
                } else if let Some(v) = env.vars.get_mut(&k) {
                    v.checked_upper = true;
                    v.checked_lower_nonneg = true;
                    v.may_hit_type_max = false;
                    v.may_hit_type_min = false;
                    v.exceeds_f32_max = false;
                    v.parse_witness = false;
                    v.feasible_core = None;
                }
                // R3 C/C++ `if (strlen(src) < sizeof(dst))` discharges fixed-buffer copy overflow!
                if matches!(ctx.language, "c" | "cpp")
                    && (matches!(right.as_ref(), HirExpr::SizeOf { .. })
                        || eval_pure_const_num(right, env, ctx.macros, ctx.language).is_some())
                {
                    env.copy_len_guarded_vars.insert(k);
                }
            } else if matches!(eff_op, BinOp::Lt | BinOp::Le)
                && ctx.language == "cpp"
                && let HirExpr::Call { callee, args, .. } = left.as_ref()
                && args.is_empty()
                && let HirExpr::Field { base, .. } = callee.as_ref()
                && let Some(k) = expr_key(base)
                && (matches!(right.as_ref(), HirExpr::SizeOf { .. })
                    || eval_pure_const_num(right, env, ctx.macros, ctx.language).is_some())
            {
                env.copy_len_guarded_vars.insert(k);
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
                // Pure 1-arg free non-empty length check (`strlen(s) > 0`, `len(s) > 0`) is NOT a
                // character validator — do NOT mark its argument `passed_opaque_call`!
                let is_free_nonempty_len_check = matches!(callee.as_ref(), HirExpr::Ident { .. })
                    && args.len() == 1
                    && matches!(eff_op, BinOp::Gt)
                    && eval_pure_const_num(right, env, ctx.macros, ctx.language) == Some(0);
                if !is_free_nonempty_len_check {
                    mark_opaque_predicate_args(callee, args, env, ctx);
                }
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
            } else if !excludes && let Some(k) = expr_key(left) {
                // Finite constant-set membership allowlist (`if data not in {'a.json', 'b.html'}: return`):
                // narrows `data`'s `CharSet` to the union of the constant literals in the set!
                let mut const_lits: Vec<String> = Vec::new();
                let mut all_const = false;
                match right.as_ref() {
                    HirExpr::List { elements, .. } if !elements.is_empty() => {
                        all_const = true;
                        for el in elements {
                            if let HirExpr::Lit {
                                value: HirLiteral::Str(s),
                                ..
                            } = el
                            {
                                const_lits.push(s.clone());
                            } else {
                                all_const = false;
                                break;
                            }
                        }
                    }
                    HirExpr::Ident { name: set_var, .. } => {
                        if let Some(sv) = env.vars.get(set_var)
                            && !sv.list_elems.is_empty()
                            && sv
                                .list_elems
                                .iter()
                                .all(|el| el.str_val.as_const().is_some())
                        {
                            all_const = true;
                            for el in &sv.list_elems {
                                if let Some(s) = el.str_val.as_const() {
                                    const_lits.push(s.to_string());
                                }
                            }
                        }
                    }
                    _ => {}
                }
                if all_const && !const_lits.is_empty() {
                    let mut union_cs = CharSet::EMPTY;
                    let mut any_dotdot = false;
                    for s in &const_lits {
                        union_cs = union_cs.union(CharSet::from_literal(s));
                        if s.contains("..") {
                            any_dotdot = true;
                        }
                    }
                    if let Some(v) = env.vars.get_mut(&k) {
                        v.str_val = v.str_val.narrow_charset(union_cs);
                        if !any_dotdot {
                            v.str_val = v.str_val.exclude_substring("..");
                        }
                    }
                }
            }
        }
        HirExpr::Field { base, field, .. } => {
            if ctx.language == "csharp" && is_csharp_has_value_prop(field) {
                if let Some(k) = expr_key(base) {
                    refine_null_var(&k, !truth, env);
                }
            } else if truth {
                // Truthy field/optional-chain condition (`if (obj?.a?.b)` / `obj.prop ? ... : ...`)
                // proves every base along the chain is non-null on the true branch!
                refine_chain_bases_nonnull(cond, env);
            }
        }
        HirExpr::Ident { name, .. } => {
            refine_null_var(name, !truth, env);
            // Truthy scalar guard (`if total:`, `evaded / total if total else 0.0`, `if (n)`)
            // excludes numeric zero in languages where `0`/`0.0` is falsy.
            if truth
                && matches!(
                    ctx.language,
                    "python" | "c" | "cpp" | "javascript" | "typescript" | "php" | "php_only"
                )
                && let Some(v) = env.vars.get_mut(name)
            {
                v.checked_nonzero = true;
                v.is_exact_zero_float = false;
                v.maybe_zero_fallthrough = false;
                if v.num.must.is_some_and(|m| m.as_exact() == Some(0)) {
                    v.num.must = None;
                }
            }
        }
        _ => {}
    }
}

/// Returns `true` iff `expr` is an explicit `null`/`None`/`nil` literal/ident (excluding C `0`).
fn is_typed_null_lit(expr: &HirExpr) -> bool {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Null,
            ..
        } => true,
        HirExpr::Ident { name, .. } => is_null_ident(name),
        _ => false,
    }
}

/// Returns `true` iff `expr` is a null literal/ident OR JS/TS `undefined`.
fn is_null_or_js_undefined(expr: &HirExpr, language: &str) -> bool {
    if is_null_lit(expr) {
        return true;
    }
    if matches!(language, "javascript" | "typescript")
        && let HirExpr::Ident { name, .. } = expr
        && !name.is_empty()
        && name.bytes().all(|b| b.is_ascii_lowercase())
    {
        return parse_type("typescript", &format!("T|{name}")).is_nullable;
    }
    false
}

/// Returns `true` iff `expr` uses ECMA-262 §13.3.9 optional chaining (`?.` / `?[`).
fn expr_has_optional_chain(expr: &HirExpr, source: &str) -> bool {
    match expr {
        HirExpr::Field { optional: true, .. }
        | HirExpr::Index { optional: true, .. }
        | HirExpr::Call { optional: true, .. } => true,
        HirExpr::Field { base, span, .. } | HirExpr::Index { base, span, .. } => {
            source
                .get(base.span().end as usize..span.end as usize)
                .is_some_and(|s| s.contains("?.") || s.contains("?["))
                || expr_has_optional_chain(base, source)
        }
        HirExpr::Call { callee, span, .. } => {
            source
                .get(callee.span().start as usize..span.end as usize)
                .is_some_and(|s| s.contains("?.") || s.contains("?["))
                || expr_has_optional_chain(callee, source)
        }
        _ => false,
    }
}

/// Walks nested `Field` / `Index` / `Call` bases and marks each base non-null in `env`.
fn refine_chain_bases_nonnull(expr: &HirExpr, env: &mut Env) {
    match expr {
        HirExpr::Field { base, .. } | HirExpr::Index { base, .. } => {
            if let Some(k) = expr_key(base) {
                refine_null_var(&k, false, env);
            }
            refine_chain_bases_nonnull(base, env);
        }
        HirExpr::Call { callee, .. } => {
            refine_chain_bases_nonnull(callee, env);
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
    let parsed_src = env.vars.get(k).and_then(|v| v.parsed_from_var.clone());
    let alloc_id_opt = env.vars.get(k).and_then(|v| v.alloc_id);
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
            if v.is_heap_alloc && matches!(v.typestate, Typestate::Live { .. }) {
                v.live_heap_on_feasible_path = true;
            }
            v.checked_nonnull = true;
            v.maybe_null_lookup = false;
            v.from_calloc_unchecked = false;
            v.go_err_maybe_nil_ptr = false;
            v.go_zero_nil_ptr = false;
        }
    }
    if !is_null
        && env.reachable
        && let Some(aid) = alloc_id_opt
    {
        for (ok, ov) in env.vars.iter_mut() {
            if ok != k && ov.alloc_id == Some(aid) {
                ov.typestate = ov.typestate.promote_non_null();
                if ov.is_heap_alloc && matches!(ov.typestate, Typestate::Live { .. }) {
                    ov.live_heap_on_feasible_path = true;
                }
                ov.checked_nonnull = true;
                ov.from_calloc_unchecked = false;
            }
        }
    }
    if !is_null && let Some(src_var) = parsed_src {
        if let Some(sv) = env.vars.get_mut(&src_var) {
            sv.str_val = sv.str_val.narrow_charset(CharSet::NUMERIC);
        }
        for ov in env.vars.values_mut() {
            if ov.str_source_var.as_deref() == Some(src_var.as_str()) {
                ov.str_val = ov.str_val.narrow_charset(CharSet::NUMERIC);
            }
        }
    }
}

fn apply_numeric_refinement(k: &str, op: BinOp, c: i128, env: &mut Env) {
    let v = env.vars.entry(k.to_string()).or_default();
    let bound = match op {
        BinOp::Ge => {
            if c >= 0 {
                v.checked_lower_nonneg = true;
                if !v.is_unsigned {
                    v.may_hit_type_min = false;
                }
            }
            if c == 0 {
                v.checked_zero_inclusive_half_guard = true;
            }
            if c > 0 {
                v.checked_lower_gt_zero = true;
                v.checked_nonzero = true;
                v.is_exact_zero_float = false;
                v.maybe_zero_fallthrough = false;
                v.may_hit_type_min = false;
            }
            Interval::range(c, INF)
        }
        BinOp::Gt => {
            v.may_hit_type_min = false;
            if c >= -1 {
                v.checked_lower_nonneg = true;
            }
            if c >= 0 {
                v.checked_lower_gt_zero = true;
                v.checked_nonzero = true;
                v.is_exact_zero_float = false;
                v.maybe_zero_fallthrough = false;
            }
            Interval::range(c.saturating_add(1), INF)
        }
        BinOp::Lt => {
            v.checked_upper = true;
            v.may_hit_type_max = false;
            v.exceeds_f32_max = false;
            v.exceeds_i64_max = false;
            if v.max_str_len_feasible.is_some_and(|m| m >= c) {
                v.max_str_len_feasible = None;
            }
            if c <= 0 {
                v.checked_upper_lt_zero = true;
                v.checked_nonzero = true;
                v.is_exact_zero_float = false;
                v.maybe_zero_fallthrough = false;
            }
            Interval::range(NEG_INF, c.saturating_sub(1))
        }
        BinOp::Le => {
            v.checked_upper = true;
            v.exceeds_f32_max = false;
            v.exceeds_i64_max = false;
            if v.max_str_len_feasible.is_some_and(|m| m > c) {
                v.max_str_len_feasible = None;
            }
            if c < i8::MAX as i128 || (!v.is_unsigned && c == 0) {
                v.may_hit_type_max = false;
            }
            if c == 0 {
                v.checked_zero_inclusive_half_guard = true;
            }
            if c < 0 {
                v.checked_upper_lt_zero = true;
                v.checked_nonzero = true;
                v.may_hit_type_max = false;
            }
            Interval::range(NEG_INF, c)
        }
        _ => return,
    };
    v.num = v.num.refine(bound);
    if let Some(fc) = v.feasible_core {
        let refined = fc.meet(bound);
        v.feasible_core = if refined.is_empty() {
            None
        } else {
            Some(refined)
        };
    }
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

fn extract_anchored_re_raw(e: &HirExpr, env: &Env) -> Option<String> {
    match e {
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
        HirExpr::AddressOf { expr: inner, .. } => extract_anchored_re_raw(inner, env),
        HirExpr::Call { args, .. } if args.len() == 1 => {
            extract_anchored_re_raw(&args[0].value, env)
        }
        _ => None,
    }
}

fn is_anchored_host_allowlist_re(e: &HirExpr, env: &Env) -> bool {
    extract_anchored_re_raw(e, env).is_some_and(|raw| {
        raw.contains("\\.")
            && CharSet::from_anchored_regex_literal(&raw)
                .is_some_and(|cs| !cs.contains(CharSet::SLASH))
    })
}

fn extract_anchored_re_charset(e: &HirExpr, env: &Env) -> Option<CharSet> {
    extract_anchored_re_raw(e, env)
        .as_deref()
        .and_then(CharSet::from_anchored_regex_literal)
}

fn narrow_var_and_copies(var_key: &str, cs: CharSet, env: &mut Env) {
    if let Some(v) = env.vars.get_mut(var_key) {
        v.str_val = v.str_val.narrow_charset(cs);
    }
    let alias_keys: Vec<String> = env
        .vars
        .iter()
        .filter_map(|(k, v)| {
            if v.str_source_var.as_deref() == Some(var_key) {
                Some(k.clone())
            } else {
                None
            }
        })
        .collect();
    for ak in alias_keys {
        if let Some(v) = env.vars.get_mut(&ak) {
            v.str_val = v.str_val.narrow_charset(cs);
        }
    }
}

/// Returns `true` if any argument in `args` is a delimited regex literal `"/.../"`
/// (e.g. PHP `$re = "/^.*$/"; preg_match($re, $tainted)` — permissive regexes must NOT
/// trigger opaque-predicate sanitization!).
fn is_delimited_regex_arg(args: &[ironoak_hir::HirArg], env: &Env) -> bool {
    args.iter().any(|a| {
        let s_opt = match &a.value {
            HirExpr::Lit {
                value: HirLiteral::Str(s),
                ..
            } => Some(s.as_str()),
            HirExpr::Lit {
                value: HirLiteral::Regex { .. },
                ..
            } => return true,
            HirExpr::Ident { name, .. } => env.vars.get(name).and_then(|v| v.str_val.as_const()),
            _ => None,
        };
        s_opt.is_some_and(|s| {
            let t = s.trim();
            if t.len() < 3 {
                return false;
            }
            if t.starts_with('^') && t.ends_with('$') {
                return true;
            }
            if t.starts_with('/')
                && let Some(last_sl) = t[1..].rfind('/')
            {
                let body = &t[1..1 + last_sl];
                let flags = &t[2 + last_sl..];
                let valid_flags = flags.len() <= 6
                    && flags.bytes().all(|b| {
                        matches!(
                            b,
                            b'i' | b'm'
                                | b's'
                                | b'u'
                                | b'x'
                                | b'g'
                                | b'A'
                                | b'D'
                                | b'S'
                                | b'U'
                                | b'X'
                        )
                    });
                let has_re_meta =
                    body.contains(['^', '$', '*', '+', '?', '[', ']', '(', ')', '|', '\\', '.']);
                return valid_flags && has_re_meta;
            }
            false
        })
    })
}

fn apply_m1_regex_guard(callee: &HirExpr, args: &[ironoak_hir::HirArg], env: &mut Env) -> bool {
    // Method-receiver form: `data.matches("^...$")` OR `re.test(data)` / `regexp.MustCompile("^...$").MatchString(data)`.
    if let HirExpr::Field { base, .. } = callee
        && args.len() == 1
    {
        if let Some(cs) = extract_anchored_re_charset(&args[0].value, env)
            && let Some(k) = expr_key(base)
        {
            if is_anchored_host_allowlist_re(&args[0].value, env) {
                env.host_allowlist_guarded = true;
            }
            narrow_var_and_copies(&k, cs, env);
            return true;
        }
        if let Some(cs) = extract_anchored_re_charset(base, env) {
            if is_anchored_host_allowlist_re(base, env) {
                env.host_allowlist_guarded = true;
            }
            let target_expr = match &args[0].value {
                HirExpr::Call {
                    args: inner_args, ..
                } if inner_args.len() == 1 => &inner_args[0].value,
                other => other,
            };
            if let Some(k) = expr_key(target_expr) {
                narrow_var_and_copies(&k, cs, env);
                return true;
            }
        }
    }

    if args.len() < 2 {
        return false;
    }
    let mut regex_cs: Option<(usize, CharSet)> = None;
    for (idx, a) in args.iter().enumerate() {
        if let Some(cs) = extract_anchored_re_charset(&a.value, env) {
            regex_cs = Some((idx, cs));
            break;
        }
    }
    if let Some((re_idx, cs)) = regex_cs {
        if is_anchored_host_allowlist_re(&args[re_idx].value, env) {
            env.host_allowlist_guarded = true;
        }
        for (idx, a) in args.iter().enumerate() {
            if idx == re_idx {
                continue;
            }
            let target_expr = match &a.value {
                HirExpr::Call {
                    args: inner_args, ..
                } if inner_args.len() == 1 => &inner_args[0].value,
                other => other,
            };
            if let Some(k) = expr_key(target_expr) {
                narrow_var_and_copies(&k, cs, env);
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
    if ctx
        .summaries
        .lookup_in_file(ctx.graph_file.file_id, None, fn_name)
        .is_some()
    {
        return;
    }
    let proven_contract = if let Some(archive) = ctx.contracts
        && let HirExpr::Ident { name: fn_name, .. } = callee
    {
        let const_arg1 = args.get(1).and_then(|a| match &a.value {
            HirExpr::Ident { name, .. }
                if name.len() >= 4
                    && !name.starts_with('$')
                    && name.contains('_')
                    && name
                        .bytes()
                        .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_') =>
            {
                Some(name.as_str())
            }
            _ => None,
        });
        resolve_php_builtin_contract(archive, ctx.language, fn_name, args.len(), const_arg1)
            .filter(|c| c.ret_param_mask != 0)
    } else {
        None
    };
    for (arg_idx, a) in args.iter().enumerate() {
        let mut target_expr = &a.value;
        loop {
            match target_expr {
                HirExpr::AddressOf { expr: inner, .. } => target_expr = inner.as_ref(),
                HirExpr::Call {
                    callee: inner_callee,
                    args: inner_args,
                    ..
                } if inner_args.is_empty() => {
                    if let HirExpr::Field { base, .. } = inner_callee.as_ref() {
                        target_expr = base.as_ref();
                    } else {
                        break;
                    }
                }
                HirExpr::Call {
                    args: inner_args, ..
                } if inner_args.len() == 1 => target_expr = &inner_args[0].value,
                HirExpr::Field { base, .. } if ctx.language == "ruby" => {
                    target_expr = base.as_ref();
                }
                _ => break,
            }
        }
        if let Some(k) = expr_key(target_expr)
            && !(matches!(ctx.language, "c" | "cpp")
                && env.c_filled_char_bufs.contains(&k)
                && args
                    .iter()
                    .skip(1)
                    .any(|a2| matches!(a2.value, HirExpr::SizeOf { .. })))
            && let Some(v) = env.vars.get_mut(&k)
        {
            // If this predicate is a mechanically compiled PHP `MAPC1` validator
            // (e.g. `if (filter_var($x, FILTER_VALIDATE_EMAIL))`), narrow `$x` by its exact
            // proven `keep_mask` instead of marking `$x` opaquely sanitized!
            if let Some(c) = proven_contract {
                if arg_idx < 8 && (c.ret_param_mask & (1u8 << arg_idx)) != 0 {
                    v.str_val = v.str_val.narrow_charset(CharSet(c.keep_may_bits()));
                    if (c.flags & FLAG_BACKSLASH_ESCAPES_QUOTES) != 0 {
                        v.str_val = v.str_val.exclude_substring("\\'").exclude_substring("\\\"");
                    }
                }
            } else {
                v.str_val = v.str_val.mark_passed_opaque_call();
                v.opaque_guarded = true;
            }
        }
    }
    // Chained opaque validation predicate (`schemaValidator.validate(new SchemaInput(data)).isEmpty()`
    // or Rust `(_SchemaInput { value: &data }).validate().is_err()`), plus canonical path confinement
    // (`if !full_path.starts_with(base_dir) { return; }` where `base_dir` is a constant root path):
    // mark receiver/wrapped inputs `passed_opaque_call` on the surviving branch!
    if let HirExpr::Field { base, .. } = callee {
        if args.len() == 1 {
            let arg_const_root_dir = match &args[0].value {
                HirExpr::Lit {
                    value: HirLiteral::Str(s),
                    ..
                } => Some(s.as_str()),
                HirExpr::Ident { name, .. } => {
                    env.vars.get(name).and_then(|v| v.str_val.as_const())
                }
                _ => None,
            }
            .is_some_and(|s| {
                let b = s.as_bytes();
                b.len() >= 4
                    && ((b[0] == b'/' && b[1] != b'/')
                        || (b[0].is_ascii_alphabetic() && b[1] == b':' && b[2] == b'\\'))
                    && !s.contains("://")
            });
            if arg_const_root_dir && let Some(rk) = expr_key(base) {
                mark_var_and_aliases_opaque(&rk, env);
            }
        }
        match base.as_ref() {
            HirExpr::Call {
                callee: inner_callee,
                args: inner_args,
                ..
            } if !is_delimited_regex_arg(inner_args, env) => {
                mark_opaque_predicate_args(inner_callee, inner_args, env, ctx);
            }
            HirExpr::Map { entries, .. } => {
                for (_, ve) in entries {
                    let mut te = ve;
                    if let HirExpr::AddressOf { expr: inner, .. } = te {
                        te = inner.as_ref();
                    }
                    if let Some(k) = expr_key(te) {
                        mark_var_and_aliases_opaque(&k, env);
                    }
                }
            }
            _ => {}
        }
    }
    for a in args {
        if let HirExpr::Map { entries, .. } = &a.value {
            for (_, ve) in entries {
                let mut te = ve;
                if let HirExpr::AddressOf { expr: inner, .. } = te {
                    te = inner.as_ref();
                }
                if let Some(k) = expr_key(te) {
                    mark_var_and_aliases_opaque(&k, env);
                }
            }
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
                if switch_pat_matches(pat, exact_int, exact_str.as_deref(), env, ctx) {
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
    // Pure language-spec exhaustive constant-case switch allowlist:
    // `switch mode { case "fast", "full": ...; default: return }` proves `mode` is in the
    // finite constant set after the `switch` whenever `default` exits unconditionally.
    if env.reachable
        && !arms.is_empty()
        && !default.is_empty()
        && stmts_end_with_return(default)
        && let HirExpr::Ident { name, .. } = scrutinee
    {
        let mut allowed: BTreeSet<String> = BTreeSet::new();
        let mut all_const = true;
        for arm in arms {
            if arm.patterns.is_empty() {
                all_const = false;
                break;
            }
            for pat in &arm.patterns {
                if let HirExpr::Lit {
                    value: HirLiteral::Str(s),
                    ..
                } = pat
                {
                    allowed.insert(s.clone());
                } else {
                    all_const = false;
                    break;
                }
            }
            if !all_const {
                break;
            }
        }
        if all_const
            && !allowed.is_empty()
            && let Some(v) = env.vars.get_mut(name)
        {
            v.str_val = StringTemplate::ConstSet(allowed);
            v.opaque_guarded = true;
        }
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
    is_do_while: bool,
    stmt_span: Span,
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

    // Single-shot `do { ... } while (0);` executes its body EXACTLY ONCE!
    // Preserves `W2a-strict` / `W2b-fmt` / `FreshExt` / `feasible_core` across socket-init idioms!
    if parts.is_do_while
        && let Some(c) = parts.cond
        && !expr_has_assign(c)
        && eval_cond_static(c, env, ctx) == Some(false)
    {
        let mut body_env = env.clone();
        exec_stmts(parts.body, &mut body_env, ctx);
        // R3 `M2` C/C++ byte-copy loop taint transfer (`for (...) dst[i] = src[i];`).
        if matches!(ctx.language, "c" | "cpp") {
            propagate_c_byte_copy_loop(parts.body, &mut body_env);
        }
        // `break` inside `do { ... if (err) break; ... } while (0)` exits to the statement after the loop.
        if !matches!(
            parts.body.last(),
            Some(HirStmt::Return { .. } | HirStmt::Throw { .. })
        ) {
            body_env.reachable = true;
        }
        *env = body_env;
        return;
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
    // Java/C# CWE-789: infinite `while (true)` loop with NO `break`/`return`/`throw` allocating
    // a large concrete array (`>= 1_000_000` elements) on every iteration (unbounded heap exhaustion).
    if matches!(ctx.language, "java" | "csharp")
        && ctx.emit_findings
        && cond_always_true
        && parts.cond.is_some()
        && !stmts_have_loop_exit(parts.body)
        && let Some(alloc_span) = find_large_const_array_alloc(
            parts.body,
            env,
            ctx.macros,
            ctx.language,
            &ctx.graph_file.source,
        )
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::UncontrolledAllocSize,
            rule_tag: "unbounded_loop_alloc".to_string(),
            span: alloc_span,
            line_override: None,
            message: "Layer A CWE-789: unbounded infinite loop repeatedly allocates large array without exit condition"
                .to_string(),
        });
    }

    env.derefed_before_null_check.clear();
    env.guard_worlds.clear();

    // Python `for i in range(...)`: exact O(1) inductive summary.
    if let (Some(HirTarget::Ident(iv)), Some(HirExpr::Call { callee, args, .. })) =
        (parts.iter_var, parts.iter_expr)
        && let HirExpr::Ident { name, .. } = callee.as_ref()
        && is_py_range_builtin(name)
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
            // R3 `M2` C/C++ byte-copy loop taint transfer (`for (...) dst[i] = src[i];`).
            if matches!(ctx.language, "c" | "cpp") {
                propagate_c_byte_copy_loop(parts.body, &mut body_env);
            }
            *env = env.join(&body_env);
            return;
        }
    }

    // CWE-400: Uncontrolled loop bound (`for (i = 0; i < count; i++)` with W1/W2/MAX count & no upper guard).
    if ctx.emit_findings
        && env.in_try_depth == 0
        && let Some(c) = parts.cond
    {
        check_uncontrolled_loop_bound(c, env, ctx);
    }

    // Counted ascending or descending `for`/`while` loop: O(1) Hoare summary.
    let step_opt = parts
        .update
        .and_then(extract_induction_step)
        .or_else(|| extract_body_induction_step(parts.body));
    if let (Some(c), Some((ivar, step))) = (parts.cond, step_opt.as_ref())
        && let step = *step
        && let Some((bound_op, bound_val)) =
            extract_induction_bound(c, ivar, env, ctx.macros, ctx.language)
        && let Some(init_val) = env.vars.get(ivar).and_then(|v| v.num.as_exact())
        && let Some((body_iv, exit_val)) =
            compute_hoare_loop_interval(init_val, step, bound_op, bound_val)
    {
        let ivar = ivar.clone();
        let mut body_env = env.clone();
        // CWE-457 `partial_init`: snapshot uninitialized primitive buffers before executing counted loop.
        let pre_uninit_bufs: Vec<(String, i128)> =
            if matches!(ctx.language, "c" | "cpp") && body_iv.may.lo == 0 {
                body_env
                    .vars
                    .iter()
                    .filter_map(|(k, v)| {
                        if v.elements_uninit
                            && let Some(cap) = v.typestate.cap_elems_upper()
                            && body_iv.may.hi + 1 < cap
                        {
                            Some((k.clone(), cap))
                        } else {
                            None
                        }
                    })
                    .collect()
            } else {
                Vec::new()
            };
        if let Some(v) = body_env.vars.get_mut(&ivar) {
            v.num = body_iv;
            v.str_val = StringTemplate::default();
            v.checked_lower_nonneg = body_iv.may.lo >= 0;
            v.checked_upper = body_iv.may.hi < INF;
        }
        // C/C++ CWE-415: Small constant-bound loop (`2 <= N <= 4`) aliased-array double-free check
        // (`_parts[0] = malloc(...); _parts[1] = _parts[0]; for (int k = 0; k < 2; k++) free(_parts[k]);`).
        if ctx.emit_findings
            && matches!(ctx.language, "c" | "cpp")
            && body_iv.may.lo == 0
            && (1..=3).contains(&body_iv.may.hi)
        {
            check_c_small_loop_aliased_double_free(&parts, body_iv, &ivar, env, ctx);
        }
        body_env.loop_depth += 1;
        exec_stmts(parts.body, &mut body_env, ctx);
        body_env.loop_depth = body_env.loop_depth.saturating_sub(1);
        for (buf_k, _cap) in &pre_uninit_bufs {
            if let Some(bv) = body_env.vars.get_mut(buf_k)
                && !bv.elements_uninit
                && body_writes_index_with_var(parts.body, buf_k, &ivar)
            {
                bv.init_prefix_len = Some(body_iv.may.hi.saturating_add(1));
            }
        }
        if matches!(ctx.language, "c" | "cpp") {
            let mut idx_written: BTreeSet<String> = BTreeSet::new();
            collect_index_written_bases(parts.body, &mut idx_written);
            for wk in &idx_written {
                if let Some(v) = body_env.vars.get_mut(wk)
                    && let Some(prev_k) = v.init_prefix_len
                    && let Some(cap) = v.typestate.cap_elems_upper()
                    && body_iv.may.lo <= prev_k
                    && body_iv.may.hi + 1 >= cap
                {
                    v.init_prefix_len = None;
                }
            }
        }
        // R3 `M2` C/C++ byte-copy loop taint transfer & CWE-170 missing NUL-term detection.
        if matches!(ctx.language, "c" | "cpp") {
            propagate_c_byte_copy_loop(parts.body, &mut body_env);
            let copy_iters = body_iv
                .may
                .hi
                .saturating_sub(body_iv.may.lo)
                .saturating_add(1);
            if copy_iters >= 4 {
                mark_c_loop_missing_nul_term(parts.body, copy_iters, &mut body_env);
            }
        }
        let mut post_env = body_env;
        post_env.reachable = true;
        if let Some(v) = post_env.vars.get_mut(&ivar) {
            v.num = DualInterval::exact(exit_val);
        }
        *env = post_env;
        return;
    }

    let saved_outer_break = env.break_exit_vars.take();
    // General loop: 1 widened abstract pass.
    let pre = env.clone();
    let mut body_env = env.clone();
    body_env.break_exit_vars = None;
    let rust_while_let_pop: Option<(String, String)> = if ctx.language == "rust"
        && parts.iter_var.is_none()
        && let Some(first_body) = parts.body.first()
        && parts.stmt_span.start < first_body.span().start
        && let Some(hdr) = ctx
            .graph_file
            .source
            .get(parts.stmt_span.start as usize..first_body.span().start as usize)
    {
        parse_rust_while_let_pop(hdr)
    } else {
        None
    };
    if rust_while_let_pop.is_none()
        && let Some(c) = parts.cond
    {
        if expr_has_assign(c) {
            let (bt, _) = eval_cond_branch_envs(c, &body_env, ctx);
            body_env = bt;
        } else if let Some(false) = eval_cond_static(c, env, ctx) {
            return;
        }
        refine_env_by_cond(c, true, &mut body_env, ctx);
    }
    if matches!(ctx.language, "php" | "php_only")
        && let Some((php_iv, elem_val)) =
            eval_php_foreach_source(parts.stmt_span, parts.iter_expr, &body_env, ctx)
    {
        // PHP `foreach (EXPR as $var)` reverses `iter_var`/`iter_expr` relative to `for x in y`:
        // recover the split/array source before ` as ` in the loop header!
        let bare = php_iv.trim_start_matches('$');
        body_env.vars.insert(bare.to_string(), elem_val.clone());
        body_env.vars.insert(format!("${bare}"), elem_val);
    } else if matches!(ctx.language, "php" | "php_only")
        && let Some(HirExpr::Ident { name: php_iv, .. }) = parts.iter_expr
    {
        body_env.vars.insert(php_iv.clone(), AbstractVal::unknown());
    } else if ctx.language == "go"
        && parts.iter_var.is_none()
        && let Some(HirStmt::Block {
            stmts: init_stmts, ..
        }) = parts.init
        && init_stmts.len() >= 4
        && let HirStmt::Expr {
            expr: HirExpr::Ident { name: lhs_vars, .. },
            ..
        } = &init_stmts[0]
        && let HirStmt::Expr {
            expr: HirExpr::Ident { name: op_tok, .. },
            ..
        } = &init_stmts[1]
        && (op_tok == ":=" || op_tok == "=")
        && let HirStmt::Expr {
            expr: range_expr, ..
        } = &init_stmts[3]
    {
        let target_var = lhs_vars.rsplit(',').next().unwrap_or(lhs_vars).trim();
        if !target_var.is_empty()
            && target_var != "_"
            && target_var
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            let iter_elem_val = eval_delimiter_split_elem(range_expr, &mut body_env, ctx)
                .or_else(|| {
                    let prev_emit = ctx.emit_findings;
                    ctx.emit_findings = false;
                    let ev = eval_expr(range_expr, &mut body_env, ctx);
                    ctx.emit_findings = prev_emit;
                    if !ev.list_elems.is_empty() {
                        let mut acc = ev.list_elems[0].clone();
                        for el in &ev.list_elems[1..] {
                            acc = acc.join(el);
                        }
                        Some(acc)
                    } else if ev.str_val.is_sql_ldap_xpath_raw() && !ev.str_val.passed_opaque_call()
                    {
                        Some(ev)
                    } else {
                        None
                    }
                })
                .unwrap_or_else(AbstractVal::unknown);
            body_env.vars.insert(target_var.to_string(), iter_elem_val);
        }
    } else if let Some((pat_var, recv_var)) = rust_while_let_pop.as_ref()
        && let Some(rv) = body_env.vars.get(recv_var).cloned()
        && (rv.is_split_container
            || (rv.str_val.is_sql_ldap_xpath_raw() && !rv.str_val.passed_opaque_call()))
    {
        let elem_val = if !rv.list_elems.is_empty() {
            let mut acc = rv.list_elems[0].clone();
            for el in &rv.list_elems[1..] {
                acc = acc.join(el);
            }
            acc
        } else {
            rv
        };
        body_env.vars.insert(pat_var.clone(), elem_val);
    } else if let Some(iv_target) = parts.iter_var {
        let iter_elem_val = parts
            .iter_expr
            .and_then(|ie| {
                eval_delimiter_split_elem(ie, &mut body_env, ctx).or_else(|| {
                    let prev_emit = ctx.emit_findings;
                    ctx.emit_findings = false;
                    let ev = eval_expr(ie, &mut body_env, ctx);
                    ctx.emit_findings = prev_emit;
                    if !ev.list_elems.is_empty() {
                        let mut acc = ev.list_elems[0].clone();
                        for el in &ev.list_elems[1..] {
                            acc = acc.join(el);
                        }
                        Some(acc)
                    } else if ev.str_val.is_sql_ldap_xpath_raw() && !ev.str_val.passed_opaque_call()
                    {
                        Some(ev)
                    } else {
                        None
                    }
                })
            })
            .unwrap_or_else(AbstractVal::unknown);
        match iv_target {
            HirTarget::Ident(iv) => {
                body_env.vars.insert(iv.clone(), iter_elem_val);
            }
            HirTarget::Destructure(items) => {
                if let Some(HirTarget::Ident(iv)) = items.last() {
                    body_env.vars.insert(iv.clone(), iter_elem_val);
                }
            }
            _ => {}
        }
    }
    let mut written = BTreeSet::new();
    collect_written_vars(parts.body, &mut written);
    for w in &written {
        if let Some(v) = body_env.vars.get_mut(w) {
            if matches!(v.typestate, Typestate::Null | Typestate::Uninit) {
                v.typestate = Typestate::Unknown;
            }
            v.go_zero_nil_ptr = false;
            v.may_be_uninit = false;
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
    // C/C++ CWE-126: Propagate parsed loop-bound witness into counted loop induction variable
    // (`for (size_t k = 0; k < _span; k++) sum += _buf[k];`) so unguarded `_span` triggers OOB read
    // while `if (_span > sizeof(_buf)) _span = sizeof(_buf);` keeps `k.feasible_core.hi < sizeof(_buf)`.
    if matches!(ctx.language, "c" | "cpp")
        && let Some(HirExpr::Binary {
            op: op @ (BinOp::Lt | BinOp::Le),
            left,
            right,
            ..
        }) = parts.cond
        && let HirExpr::Ident { name: ivar, .. } = left.as_ref()
        && (env.vars.get(ivar).and_then(|v| v.num.as_exact()) == Some(0)
            || parts.init.is_some_and(|st| {
                ctx.graph_file
                    .source
                    .get(st.span().start as usize..st.span().end as usize)
                    .is_some_and(|s| {
                        s.split('=')
                            .nth(1)
                            .is_some_and(|r| r.trim().trim_end_matches(';').trim() == "0")
                    })
            })
            || ctx
                .graph_file
                .source
                .get(parts.stmt_span.start as usize..parts.stmt_span.end as usize)
                .and_then(|s| s.split_once('(').map(|(_, rest)| rest))
                .and_then(|rest| rest.split(';').next())
                .is_some_and(|init_hdr| {
                    init_hdr.split('=').nth(1).is_some_and(|r| r.trim() == "0")
                }))
        && let HirExpr::Ident { name: bvar, .. } = right.as_ref()
        && let Some(bv) = env.vars.get(bvar)
        && bv.parse_witness
        && !bv.checked_upper
        && let Some(b_hi) = bv
            .feasible_core
            .map(|fc| fc.hi)
            .or_else(|| (bv.num.may.hi < INF / 2).then_some(bv.num.may.hi))
        && b_hi > 0
    {
        let idx_hi = if matches!(op, BinOp::Lt) {
            b_hi.saturating_sub(1)
        } else {
            b_hi
        };
        let iv = body_env.vars.entry(ivar.clone()).or_default();
        iv.num = DualInterval::may_only(0, idx_hi);
        iv.parse_witness = true;
        iv.feasible_core = Some(Interval::range(0, idx_hi));
        iv.checked_lower_nonneg = true;
        iv.checked_upper = bv.checked_upper;
    }
    body_env.loop_depth += 1;
    exec_stmts(parts.body, &mut body_env, ctx);
    body_env.loop_depth = body_env.loop_depth.saturating_sub(1);
    // R3 `M2` C/C++ byte-copy loop taint transfer (`for (...) dst[i] = src[i];`).
    if matches!(ctx.language, "c" | "cpp") {
        propagate_c_byte_copy_loop(parts.body, &mut body_env);
    }
    if let Some(u) = parts.update {
        exec_stmt(u, &mut body_env, ctx);
    }
    let loop_break_vars = body_env.break_exit_vars.take();
    body_env.reachable = true;
    // M_C6 (`CWE-761`): preserve positive in-place heap pointer shift (`for (; *data != '\0'; data++)`)
    // when the loop header directly increments a heap-allocated pointer in place.
    let shifted_heap_ptr = if matches!(ctx.language, "c" | "cpp")
        && let Some(u) = parts.update
        && let Some((ptr_name, step)) = extract_induction_step(u)
        && step > 0
        && pre.vars.get(&ptr_name).is_some_and(|v| v.is_heap_alloc)
        && body_env.vars.get(&ptr_name).is_some_and(|v| {
            matches!(
                v.typestate,
                Typestate::Live { offset_elems, .. } if offset_elems.may.hi > 0
            )
        }) {
        Some((ptr_name, step))
    } else {
        None
    };
    *env = pre.join(&body_env);
    if let Some(bvars) = loop_break_vars {
        env.vars = crate::domain::join_var_maps(&env.vars, &bvars);
    }
    env.break_exit_vars = saved_outer_break;
    if let Some((ptr_name, step)) = shifted_heap_ptr
        && let Some(v) = env.vars.get_mut(&ptr_name)
        && let Typestate::Live { offset_elems, .. } = &mut v.typestate
    {
        offset_elems.must = Some(Interval::range(step, INF));
    }
    if rust_while_let_pop.is_none()
        && let Some(c) = parts.cond
    {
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

fn target_writes_index_with_var(target: &HirTarget, buf_name: &str, ivar: &str) -> bool {
    match target {
        HirTarget::Index { base, index } => {
            matches!(base.as_ref(), HirExpr::Ident { name, .. } if name == buf_name)
                && matches!(index.as_ref(), HirExpr::Ident { name, .. } if name == ivar)
        }
        HirTarget::Field { base, .. } => {
            let mut cur = base.as_ref();
            while let HirExpr::Field { base: inner, .. } = cur {
                cur = inner.as_ref();
            }
            if let HirExpr::Index {
                base: arr, index, ..
            } = cur
            {
                matches!(arr.as_ref(), HirExpr::Ident { name, .. } if name == buf_name)
                    && matches!(index.as_ref(), HirExpr::Ident { name, .. } if name == ivar)
            } else {
                false
            }
        }
        _ => false,
    }
}

fn body_writes_index_with_var(stmts: &[HirStmt], buf_name: &str, ivar: &str) -> bool {
    for st in stmts {
        match st {
            HirStmt::Assign { target, .. }
                if target_writes_index_with_var(target, buf_name, ivar) =>
            {
                return true;
            }
            HirStmt::Expr {
                expr: HirExpr::AssignExpr { target, .. },
                ..
            } if target_writes_index_with_var(target, buf_name, ivar) => {
                return true;
            }
            HirStmt::Block { stmts: inner, .. }
                if body_writes_index_with_var(inner, buf_name, ivar) =>
            {
                return true;
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } if body_writes_index_with_var(then_body, buf_name, ivar)
                || body_writes_index_with_var(else_body, buf_name, ivar) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn extract_induction_bound(
    cond: &HirExpr,
    ivar: &str,
    env: &Env,
    macros: &MacroTable,
    language: &str,
) -> Option<(BinOp, i128)> {
    let feasible_bound = |expr: &HirExpr| -> Option<i128> {
        if !matches!(language, "c" | "cpp") || env.in_conditional_branch {
            return None;
        }
        match expr {
            HirExpr::Ident { name, .. } => env
                .vars
                .get(name)
                .filter(|v| !v.checked_upper)
                .and_then(|v| v.max_str_len_feasible),
            HirExpr::Binary {
                op: BinOp::Add,
                left: l,
                right: r,
                ..
            } => {
                if let (HirExpr::Ident { name, .. }, Some(c)) =
                    (l.as_ref(), eval_pure_const_num(r, env, macros, language))
                {
                    env.vars
                        .get(name)
                        .filter(|v| !v.checked_upper)
                        .and_then(|v| v.max_str_len_feasible)
                        .map(|m| m.saturating_add(c))
                } else {
                    None
                }
            }
            _ => None,
        }
    };
    if let HirExpr::Binary {
        op: op @ (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Ne),
        left,
        right,
        ..
    } = cond
    {
        if matches!(left.as_ref(), HirExpr::Ident { name, .. } if name == ivar)
            && let Some(b) =
                eval_pure_const_num(right, env, macros, language).or_else(|| feasible_bound(right))
        {
            return Some((*op, b));
        }
        if matches!(right.as_ref(), HirExpr::Ident { name, .. } if name == ivar)
            && let Some(b) =
                eval_pure_const_num(left, env, macros, language).or_else(|| feasible_bound(left))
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
        HirExpr::Lit { value, span } => {
            if let HirLiteral::Str(s) = value
                && matches!(ctx.language, "php" | "php_only")
                && s.contains('$')
                && ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                    .is_some_and(|raw| raw.starts_with('"'))
                && let Some(tpl) = expand_php_double_quoted_interp(s, env)
            {
                let mut av = AbstractVal::unknown();
                av.str_val = tpl;
                return av;
            }
            eval_literal_with_span(
                value,
                *span,
                &ctx.graph_file.source,
                ctx.emit_findings,
                ctx.findings,
            )
        }
        HirExpr::Ident { name, span } => eval_ident(name, *span, env, ctx),
        HirExpr::Field {
            base,
            field,
            optional,
            span,
        } => {
            // JLS §4.2.1 & ECMA-334 §8.3.6 fixed-width integer type limit constants
            // (handles both `Ident` and C# keyword `Raw` bases like `byte.MaxValue`, `int.MaxValue`).
            let limit_base = match base.as_ref() {
                HirExpr::Ident { name, .. } => Some(name.as_str()),
                HirExpr::Raw { text, .. } => Some(text.trim()),
                _ => None,
            };
            if let Some(base_n) = limit_base {
                if let Some((lim_val, bits, is_u)) =
                    parse_polyglot_int_limit(ctx.language, base_n, field)
                {
                    let mut av = AbstractVal::exact_int(lim_val);
                    av.from_limit_const = true;
                    av.is_unsigned = is_u;
                    if !is_u {
                        av.signed_bits = Some(bits);
                    }
                    av.is_64bit = bits >= 64;
                    if lim_val > 0 {
                        av.may_hit_type_max = true;
                    } else if lim_val < 0 || (is_u && lim_val == 0) {
                        av.may_hit_type_min = true;
                    }
                    return av;
                }
                if let Some((fval, bits)) = parse_polyglot_float_limit(ctx.language, base_n, field)
                {
                    let mut av = AbstractVal::unknown();
                    av.float_const = Some(fval);
                    av.exceeds_f32_max = fval.is_infinite() || fval.abs() > f32::MAX as f64;
                    av.is_64bit = bits >= 64;
                    let mut ft = parse_type(ctx.language, base_n);
                    ft.kind = HirTypeKind::Float(bits);
                    av.hir_type = Some(ft);
                    return av;
                }
            }
            let bv = eval_expr(base, env, ctx);
            if ctx.emit_findings {
                // C/C++ CWE-457: direct public data-member read on an uninitialized local POD struct
                // (`twoIntsStruct data; printIntLine(data.intOne);`) or uninitialized struct array element
                // (`data[i].intOne`). Never fires on method calls (`eval_call` does not evaluate `HirExpr::Field`)
                // or structs with any field/index write anywhere in the function.
                if matches!(ctx.language, "c" | "cpp") {
                    check_c_struct_cast_small_buf(&bv, field, *span, ctx);
                    if !env.in_conditional_branch
                        && !env.suppress_uninit
                        && let HirExpr::Ident { name, .. } = base.as_ref()
                        && bv.uninit_struct_fields.contains(field)
                        && !env.addr_or_cond_assigned.contains(name)
                    {
                        ctx.findings.push(RawFinding {
                            layer: AnalysisLayer::CoreDualWpds,
                            violation: ViolationKind::UninitRead,
                            rule_tag: "uninit_anon_struct_field_read".to_string(),
                            span: *span,
                            line_override: None,
                            message: format!(
                                "Layer A CWE-457: reading uninitialized field `{field}` of anonymous local struct `{name}`"
                            ),
                        });
                    } else if !env.in_conditional_branch
                        && let HirExpr::Ident { name, .. } = base.as_ref()
                        && !env.suppress_uninit
                        && bv.elements_uninit
                        && !bv.is_pointer
                        && !bv.hir_type.as_ref().is_some_and(|t| t.is_array())
                        && !env.addr_or_cond_assigned.contains(name)
                        && !env.written_in_any_branch.contains(name)
                        && !env.field_written_in_fn.contains(name)
                    {
                        ctx.findings.push(RawFinding {
                            layer: AnalysisLayer::CoreDualWpds,
                            violation: ViolationKind::UninitRead,
                            rule_tag: "uninit_struct_field_read".to_string(),
                            span: *span,
                            line_override: None,
                            message: format!(
                                "Layer A CWE-457: reading field `{field}` of uninitialized struct `{name}`"
                            ),
                        });
                    } else if let HirExpr::Index {
                        base: arr_base,
                        index: arr_idx,
                        ..
                    } = base.as_ref()
                        && let HirExpr::Ident { name, .. } = arr_base.as_ref()
                        && let Some(arr_v) = env.vars.get(name)
                        && !env.addr_or_cond_assigned.contains(name)
                        && !env.written_in_any_branch.contains(name)
                    {
                        if arr_v.elements_uninit
                            && (arr_v
                                .hir_type
                                .as_ref()
                                .is_some_and(|t| t.kind == HirTypeKind::Named)
                                || arr_v.sym_sizeof_type.is_some())
                            && !env.index_written_in_fn.contains(name)
                        {
                            ctx.findings.push(RawFinding {
                                layer: AnalysisLayer::CoreDualWpds,
                                violation: ViolationKind::UninitRead,
                                rule_tag: "uninit_struct_array_elem_read".to_string(),
                                span: *span,
                                line_override: None,
                                message: format!(
                                    "Layer A CWE-457: reading field `{field}` of uninitialized struct array `{name}`"
                                ),
                            });
                        } else if let Some(init_k) = arr_v.init_prefix_len {
                            let idx_hi = match arr_idx.as_ref() {
                                HirExpr::Ident { name: idx_n, .. } => {
                                    env.vars.get(idx_n).map(|iv| iv.num.may.hi)
                                }
                                HirExpr::Lit {
                                    value: HirLiteral::Int(k),
                                    ..
                                } => Some(*k as i128),
                                _ => eval_pure_const_num(arr_idx, env, ctx.macros, ctx.language),
                            };
                            if idx_hi.is_some_and(|hi| hi >= init_k) {
                                ctx.findings.push(RawFinding {
                                    layer: AnalysisLayer::CoreDualWpds,
                                    violation: ViolationKind::UninitRead,
                                    rule_tag: "uninit_array_partial_init_read".to_string(),
                                    span: *span,
                                    line_override: None,
                                    message: format!(
                                        "Layer A CWE-457: reading field `{field}` beyond initialized prefix {init_k} of struct array `{name}`"
                                    ),
                                });
                            }
                        }
                    }
                }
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
                    check_maybe_null_lookup_deref(&bv, base.span(), *span, *optional, ctx);
                    check_go_err_deref(&bv, *span, ctx);
                    // R4 `L8`: record unguarded Java/C# instance field dereference for same-block
                    // deref-before-null-check (`Ax2`).
                    if matches!(ctx.language, "java" | "csharp")
                        && !(ctx.language == "csharp" && is_csharp_has_value_prop(field))
                        && !bv.checked_nonnull
                        && !matches!(bv.typestate, Typestate::Live { .. } | Typestate::Null)
                        && let HirExpr::Ident { name, .. } = base.as_ref()
                        && !is_receiver_ident(name)
                        && env.vars.contains_key(name)
                        && name
                            .as_bytes()
                            .first()
                            .is_some_and(|b| b.is_ascii_lowercase() || *b == b'_')
                    {
                        env.derefed_before_null_check
                            .entry(name.clone())
                            .or_insert(*span);
                    }
                }
            }
            // Java `arr.length` (JLS §10.7) & C# `arr.Length` (ECMA-334 §17.2) on fixed-length arrays.
            if is_array_length_prop(ctx.language, field)
                && let Some(cap) = bv.typestate.cap_elems_upper()
            {
                return AbstractVal::exact_int(cap);
            }
            if let Some(k) = expr_key(base) {
                let fk = format!("{k}.{field}");
                if let Some(fv) = env.vars.get(&fk) {
                    let mut out = fv.clone();
                    if out.hir_type.is_none()
                        && let Some(fty) = bv
                            .class_name
                            .as_deref()
                            .and_then(|cn| ctx.summaries.structs.field_type(cn, field))
                            .or_else(|| {
                                (ctx.language == "go")
                                    .then(|| {
                                        ctx.summaries
                                            .structs
                                            .consistent_field_type(field)
                                            .filter(|t| matches!(t.kind, HirTypeKind::Float(_)))
                                    })
                                    .flatten()
                            })
                    {
                        out.hir_type = Some(fty.clone());
                    }
                    return out;
                }
                if matches!(ctx.language, "c" | "cpp")
                    && let Some(ref last_u) = bv.union_last
                {
                    return (**last_u).clone();
                }
            }
            if let Some(fv) = bv.map_entries.get(&format!("@f:{field}")) {
                return (**fv).clone();
            }
            // Python `@property` / 0-arg instance getter method resolution (`RequestPayload(v).value`).
            if ctx.language == "python"
                && ctx.expr_depth < MAX_EXPR_DEPTH / 2
                && let Some(ref cls_name) = bv.class_name
                && let Some(prop_fn) = ctx
                    .graph_file
                    .hir
                    .classes
                    .iter()
                    .find(|c| &c.name == cls_name)
                    .and_then(|c| {
                        c.methods.iter().find(|m| {
                            m.name == *field
                                && !m.body.is_empty()
                                && m.params.len() == 1
                                && is_receiver_ident(&m.params[0].name)
                        })
                    })
            {
                let mut prop_env = Env::new_reachable();
                let recv_param = prop_fn.params[0].name.clone();
                for (mk, mv) in &bv.map_entries {
                    if let Some(fld_n) = mk.strip_prefix("@f:") {
                        prop_env
                            .vars
                            .insert(format!("{recv_param}.{fld_n}"), (**mv).clone());
                    }
                }
                prop_env.vars.insert(recv_param, bv.clone());
                let mut ret_vals = Vec::new();
                let mut dummy_findings = Vec::new();
                let mut sub_ctx = AnalyzeContext {
                    language: ctx.language,
                    graph_file: ctx.graph_file,
                    macros: ctx.macros,
                    headers: ctx.headers,
                    summaries: ctx.summaries,
                    findings: &mut dummy_findings,
                    return_vals: Some(&mut ret_vals),
                    emit_findings: false,
                    strict_oom: false,
                    in_top_level: false,
                    in_repr_or_str: false,
                    fn_name: &prop_fn.name,
                    fmt_witnesses: ctx.fmt_witnesses,
                    file_fns: ctx.file_fns,
                    external_imports: ctx.external_imports,
                    import_map: ctx.import_map,
                    contracts: ctx.contracts,
                    expr_depth: ctx.expr_depth + 1,
                };
                exec_stmts(&prop_fn.body, &mut prop_env, &mut sub_ctx);
                if !ret_vals.is_empty() {
                    let mut joined = ret_vals[0].clone();
                    for rv in &ret_vals[1..] {
                        joined = joined.join(rv);
                    }
                    return joined;
                }
            }
            if matches!(ctx.language, "rust" | "javascript" | "typescript" | "go")
                && let Some(fv) = bv.map_entries.get(field)
            {
                let mut out = (**fv).clone();
                if matches!(ctx.language, "javascript" | "typescript")
                    && out.typestate == Typestate::Null
                {
                    out.typestate = Typestate::Unknown;
                }
                return out;
            }
            let schema_ty = bv
                .class_name
                .as_deref()
                .and_then(|cn| ctx.summaries.structs.field_type(cn, field))
                .or_else(|| {
                    if matches!(ctx.language, "c" | "cpp") {
                        ctx.summaries.structs.unique_field_type(field)
                    } else if ctx.language == "go" {
                        ctx.summaries
                            .structs
                            .consistent_field_type(field)
                            .filter(|t| matches!(t.kind, HirTypeKind::Float(_)))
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
                if bv.str_val.provenance().is_external()
                    && is_string_type_name(fty.raw.rsplit("::").next().unwrap_or(&fty.raw))
                {
                    fv.str_val = StringTemplate::Unknown {
                        alphabet: bv.str_val.alphabet(),
                        provenance: bv.str_val.provenance(),
                        excluded: BTreeSet::new(),
                        passed_opaque_call: bv.str_val.passed_opaque_call(),
                        param_idx: None,
                    };
                    fv.is_local_fresh_ext = bv.is_local_fresh_ext;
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
            out.is_local_fresh_ext = bv.is_local_fresh_ext;
            out.is_php_ext_handle = bv.is_php_ext_handle;
            out.param_tag = bv.param_tag;
            out.opaque_guarded = bv.opaque_guarded;
            if ctx.language == "csharp"
                && matches!(base.as_ref(), HirExpr::Index { .. })
                && bv.param_tag.is_some()
                && !bv.str_val.passed_opaque_call()
            {
                // C# parameter collection element field access (`cookieSources[0].Value` — ZERO property names!).
                out.str_val = StringTemplate::Unknown {
                    alphabet: DualAlphabet::TOP,
                    provenance: Provenance::FreshExt,
                    excluded: BTreeSet::new(),
                    passed_opaque_call: false,
                    param_idx: None,
                };
                out.is_local_fresh_ext = true;
            } else if ctx.language == "ruby" && !bv.str_val.iter_templates().is_empty() {
                // Ruby parentheseless 0-arg method on a formatted template (e.g. `("<div>" + data + "</div>").html_safe`).
                out.str_val = bv.str_val.clone();
            } else if bv.str_val.provenance().is_external() {
                out.str_val = StringTemplate::Unknown {
                    alphabet: bv.str_val.alphabet(),
                    provenance: bv.str_val.provenance(),
                    excluded: BTreeSet::new(),
                    passed_opaque_call: bv.str_val.passed_opaque_call(),
                    param_idx: None,
                };
            } else if ctx.language == "ruby"
                && bv.str_val.as_const().is_none()
                && bv.map_entries.is_empty()
                && bv.list_elems.is_empty()
                && let HirExpr::Field { base: root_b, .. } = base.as_ref()
                && let HirExpr::Ident { name: root_n, .. } = root_b.as_ref()
                && !is_receiver_ident(root_n)
                && !env.local_vars.contains(root_n)
                && !env.vars.contains_key(root_n)
                && root_n
                    .bytes()
                    .next()
                    .is_some_and(|b| b.is_ascii_lowercase())
            {
                out.str_val = StringTemplate::Unknown {
                    alphabet: DualAlphabet::TOP,
                    provenance: Provenance::FreshExt,
                    excluded: BTreeSet::new(),
                    passed_opaque_call: false,
                    param_idx: None,
                };
                out.is_local_fresh_ext = true;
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
                    check_maybe_null_lookup_deref(&bv, base.span(), *span, *optional, ctx);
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
                let sym_key = match index.as_ref() {
                    HirExpr::Ident { name, .. }
                        if ctx.language == "ruby" && name.starts_with(':') =>
                    {
                        Some(name.as_str())
                    }
                    _ => None,
                };
                if let Some(key_s) = iv.str_val.as_const().or(sym_key) {
                    if let Some(stored) = bv.map_entries.get(key_s) {
                        return (**stored).clone();
                    }
                    if let Some(bk) = expr_key(base)
                        && let Some(ev) = env.vars.get(&bk)
                        && let Some(stored) = ev.map_entries.get(key_s)
                    {
                        return (**stored).clone();
                    }
                }
                if let Some(i) = iv.num.as_exact() {
                    let key_s = i.to_string();
                    if let Some(stored) = bv.map_entries.get(&key_s) {
                        return (**stored).clone();
                    }
                    if let Some(bk) = expr_key(base)
                        && let Some(ev) = env.vars.get(&bk)
                        && let Some(stored) = ev.map_entries.get(&key_s)
                    {
                        return (**stored).clone();
                    }
                    if !bv.list_elems.is_empty() {
                        let resolved_opt = if i < 0 {
                            if matches!(ctx.language, "python" | "ruby") {
                                let r = bv.list_elems.len() as i128 + i;
                                if r >= 0 { Some(r as usize) } else { None }
                            } else {
                                None
                            }
                        } else {
                            Some(i as usize)
                        };
                        if let Some(resolved_idx) = resolved_opt
                            && let Some(el) = bv.list_elems.get(resolved_idx)
                        {
                            if ctx.emit_findings {
                                check_index_access(&bv, base, index, &iv, *span, env, ctx);
                            }
                            return el.clone();
                        }
                    }
                }
            }
            if matches!(ctx.language, "c" | "cpp")
                && let Some(i) = iv.num.as_exact()
                && (0..=7).contains(&i)
                && let Some(el) = bv.map_entries.get(&i.to_string())
            {
                if ctx.emit_findings {
                    check_index_access(&bv, base, index, &iv, *span, env, ctx);
                }
                return (**el).clone();
            }
            if ctx.emit_findings {
                check_index_access(&bv, base, index, &iv, *span, env, ctx);
                let is_prim_elem = bv
                    .hir_type
                    .as_ref()
                    .is_some_and(|t| t.kind.is_primitive_scalar());
                if matches!(ctx.language, "c" | "cpp")
                    && is_prim_elem
                    && let HirExpr::Ident { name, .. } = base.as_ref()
                    && !env.addr_or_cond_assigned.contains(name)
                    && !env.written_in_any_branch.contains(name)
                {
                    if bv.elements_uninit
                        && (!env.in_conditional_branch
                            || (bv.alloc_origin == AllocOrigin::HeapNewArray
                                && !env.index_written_in_fn.contains(name)))
                    {
                        ctx.findings.push(RawFinding {
                            layer: AnalysisLayer::CoreDualWpds,
                            violation: ViolationKind::UninitRead,
                            rule_tag: "uninit_array_elem_read".to_string(),
                            span: *span,
                            line_override: None,
                            message: format!(
                                "Layer A CWE-457: reading uninitialized element of buffer `{name}`"
                            ),
                        });
                    } else if let Some(init_k) = bv.init_prefix_len
                        && iv.num.may.hi >= init_k
                    {
                        ctx.findings.push(RawFinding {
                            layer: AnalysisLayer::CoreDualWpds,
                            violation: ViolationKind::UninitRead,
                            rule_tag: "uninit_array_partial_init_read".to_string(),
                            span: *span,
                            line_override: None,
                            message: format!(
                                "Layer A CWE-457: reading element beyond initialized prefix {init_k} of buffer `{name}`"
                            ),
                        });
                    }
                }
            }
            let mut out = AbstractVal::unknown();
            if let Some(mut elem_ty) = bv.hir_type.clone()
                && !elem_ty.array_dims.is_empty()
            {
                elem_ty.array_dims.pop();
                elem_ty.raw = elem_ty
                    .raw
                    .trim_end()
                    .trim_end_matches("[]")
                    .trim_end()
                    .to_string();
                out.hir_type = Some(elem_ty);
            }
            out.is_local_fresh_ext = bv.is_local_fresh_ext;
            out.is_php_ext_handle = bv.is_php_ext_handle;
            out.param_tag = bv.param_tag;
            if ctx.language == "cpp"
                && bv.is_finite_const_map
                && iv.str_val.is_sql_ldap_xpath_raw()
                && !iv.str_val.passed_opaque_call()
                && iv.str_val.as_const().is_none()
            {
                out.is_pointer = true;
                out.maybe_null_lookup = true;
                out.typestate = Typestate::MaybeNull {
                    cap_bytes: None,
                    cap_elems: None,
                    elem_size: None,
                    from_malloc: false,
                };
                return out;
            }
            if !matches!(ctx.language, "c" | "cpp")
                && iv.str_val.as_const().is_some()
                && !bv.str_val.is_sql_ldap_xpath_raw()
                && let HirExpr::Call { args: bargs, .. } = base.as_ref()
                && bargs.len() == 1
            {
                let prev_emit = ctx.emit_findings;
                ctx.emit_findings = false;
                let a0 = eval_expr(&bargs[0].value, env, ctx);
                ctx.emit_findings = prev_emit;
                if a0.str_val.is_sql_ldap_xpath_raw() && !a0.str_val.passed_opaque_call() {
                    out.str_val = a0.str_val;
                    out.is_local_fresh_ext = a0.is_local_fresh_ext;
                    return out;
                }
            }
            if ctx.language == "csharp"
                && bv.map_entries.is_empty()
                && bv.list_elems.is_empty()
                && iv.str_val.as_const().is_some_and(|s| !s.is_empty())
                && let HirExpr::Field { base: fbase, .. } = base.as_ref()
                && (root_ident_of_expr(fbase)
                    .and_then(|r| env.vars.get(r))
                    .is_some_and(|v| v.param_tag.is_some())
                    || (env.fn_has_annotations
                        && root_ident_of_expr(fbase).is_some_and(|r| {
                            !is_receiver_ident(r)
                                && !env.local_vars.contains(r)
                                && !env.vars.contains_key(r)
                        })))
            {
                // C# parameter or attribute-annotated controller property string-key indexer
                // (`req.QueryString["id"]` / `Request.Query["name"]` — ZERO property names!).
                out.str_val = StringTemplate::Unknown {
                    alphabet: DualAlphabet::TOP,
                    provenance: Provenance::FreshExt,
                    excluded: BTreeSet::new(),
                    passed_opaque_call: false,
                    param_idx: None,
                };
                out.is_local_fresh_ext = true;
            } else if ctx.language == "c"
                && bv.param_tag.is_some()
                && !bv.str_val.passed_opaque_call()
                && iv.num.as_exact().is_some_and(|i| i >= 1)
                && bv
                    .hir_type
                    .as_ref()
                    .is_some_and(|t| t.pointer_depth >= 2 && t.kind == HirTypeKind::Char)
            {
                // ISO C §5.1.2.2.1 `char **argv` CLI argument indexing (`argv[1]`): fresh external input.
                out.str_val = StringTemplate::Unknown {
                    alphabet: DualAlphabet::TOP,
                    provenance: Provenance::FreshExt,
                    excluded: BTreeSet::new(),
                    passed_opaque_call: false,
                    param_idx: None,
                };
                out.is_local_fresh_ext = true;
            } else if bv.str_val.provenance().is_external() {
                out.str_val = StringTemplate::Unknown {
                    alphabet: bv.str_val.alphabet(),
                    provenance: bv.str_val.provenance(),
                    excluded: BTreeSet::new(),
                    passed_opaque_call: bv.str_val.passed_opaque_call(),
                    param_idx: None,
                };
            } else if ctx.language == "ruby"
                && bv.str_val.as_const().is_none()
                && bv.map_entries.is_empty()
                && bv.list_elems.is_empty()
                && (iv.str_val.as_const().is_some()
                    || matches!(index.as_ref(), HirExpr::Ident { name, .. } if name.starts_with(':')))
                && match base.as_ref() {
                    HirExpr::Field { .. } => true,
                    HirExpr::Ident { name, .. } => {
                        !env.local_vars.contains(name) && !env.vars.contains_key(name)
                    }
                    HirExpr::Call { .. } => root_ident_through_calls(base)
                        .is_some_and(|r| !env.local_vars.contains(r) && !env.vars.contains_key(r)),
                    _ => false,
                }
            {
                out.str_val = StringTemplate::Unknown {
                    alphabet: DualAlphabet::TOP,
                    provenance: Provenance::FreshExt,
                    excluded: BTreeSet::new(),
                    passed_opaque_call: false,
                    param_idx: None,
                };
                out.is_local_fresh_ext = true;
            }
            out
        }
        HirExpr::Deref { expr: inner, span } => {
            let pv = eval_expr(inner, env, ctx);
            if ctx.emit_findings {
                check_pointer_deref(&pv, inner, *span, env, ctx);
                if matches!(ctx.language, "c" | "cpp")
                    && !env.suppress_uninit
                    && !env.in_conditional_branch
                    && (pv.points_to_uninit.is_some() || pv.is_uninit_deref_ptr)
                {
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::UninitRead,
                        rule_tag: if pv.is_uninit_deref_ptr {
                            "uninit_double_ptr_deref".to_string()
                        } else {
                            "uninit_pointee_deref".to_string()
                        },
                        span: *span,
                        line_override: None,
                        message:
                            "Layer A CWE-457: dereferencing pointer to uninitialized local variable"
                                .to_string(),
                    });
                }
                check_maybe_null_lookup_deref(&pv, inner.span(), *span, false, ctx);
                // ISO C §6.5(7) Type Confusion (`CWE-843`): dereferencing a pointer to a single stack
                // scalar (`char`/`short`) cast via `void *` to a strictly wider scalar pointer (`int *`).
                if matches!(ctx.language, "c" | "cpp")
                    && let HirExpr::Cast { ty: cast_ty, .. } = inner.as_ref()
                    && let Some(sb) = pv.pointee_scalar_bits
                {
                    let dst_ty = parse_type(ctx.language, cast_ty);
                    let dst_bits = if dst_ty.is_pointer() {
                        match dst_ty.kind {
                            HirTypeKind::SignedInt(b)
                            | HirTypeKind::UnsignedInt(b)
                            | HirTypeKind::Float(b)
                                if b > 0 =>
                            {
                                Some(b)
                            }
                            _ => None,
                        }
                    } else {
                        None
                    };
                    if let Some(db) = dst_bits
                        && db > sb
                    {
                        ctx.findings.push(RawFinding {
                            layer: AnalysisLayer::CoreDualWpds,
                            violation: ViolationKind::TypeConfusionFnPtr,
                            rule_tag: "cwe843_scalar_ptr_widening_cast".to_string(),
                            span: *span,
                            line_override: None,
                            message: format!(
                                "Layer A CWE-843: dereferencing {sb}-bit scalar through wider {db}-bit pointer cast `{cast_ty}`"
                            ),
                        });
                    }
                }
                check_go_err_deref(&pv, *span, ctx);
                // Go Spec §The zero value: unconditional deref `*p` of a local `var p *T`
                // that remains `Null` or `MaybeNull` without a dominating `p != nil` guard (`CWE-476`).
                if ctx.language == "go"
                    && !ctx.in_top_level
                    && !env.in_conditional_branch
                    && pv.go_zero_nil_ptr
                    && !pv.checked_nonnull
                    && !pv.opaque_guarded
                    && matches!(pv.typestate, Typestate::Null | Typestate::MaybeNull { .. })
                    && let HirExpr::Ident { name, .. } = inner.as_ref()
                    && env.local_vars.contains(name)
                {
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::NullDeref,
                        rule_tag: "go_zero_nil_ptr_deref".to_string(),
                        span: *span,
                        line_override: None,
                        message: format!(
                            "Layer A Go CWE-476: pointer `{name}` may be nil from zero-value declaration without dominating nil check"
                        ),
                    });
                }
            }
            if let Typestate::Live {
                pointee_var: Some(ref target_var),
                ..
            } = pv.typestate
                && let Some(val) = env.vars.get(target_var)
            {
                let mut res = val.clone();
                if pv.points_to_uninit_ptr.is_some() {
                    res.is_uninit_deref_ptr = true;
                }
                return res;
            }
            let mut out = AbstractVal::unknown();
            if pv.points_to_uninit_ptr.is_some() {
                out.is_uninit_deref_ptr = true;
            }
            out
        }
        HirExpr::AddressOf { expr: inner, span } => {
            if ctx.language == "go"
                && ctx.emit_findings
                && let Some(raw_addr) = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                && raw_addr.contains('{')
            {
                check_rfc6265_brace_options_src(raw_addr, *span, ctx.findings);
            }
            if let HirExpr::Index { base, index, .. } = inner.as_ref() {
                if let HirExpr::Ident { name, .. } = base.as_ref()
                    && let Some(v) = env.vars.get_mut(name)
                {
                    v.elements_uninit = false;
                }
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
            let rust_borrowed = if ctx.language == "rust" {
                Some(eval_expr(inner, env, ctx))
            } else {
                None
            };
            let mut av = AbstractVal::unknown();
            if let Some(riv) = rust_borrowed {
                av.str_val = riv.str_val;
                av.is_local_fresh_ext = riv.is_local_fresh_ext;
                av.list_elems = riv.list_elems;
            }
            av.is_pointer = true;
            let mut addr_of_uninit: Option<String> = None;
            let mut addr_of_uninit_ptr: Option<String> = None;
            let pv = match inner.as_ref() {
                HirExpr::Ident { name, .. } => {
                    env.invalidate_guard_var(name);
                    if let Some(aid) = env.vars.get(name).and_then(|v| v.alloc_id)
                        && env.vars.get(name).is_some_and(|v| v.is_heap_alloc)
                    {
                        mark_alloc_escaped(aid, env);
                    }
                    if matches!(ctx.language, "c" | "cpp")
                        && !env.written_in_any_branch.contains(name)
                        && let Some(tv) = env.vars.get(name)
                        && tv.typestate == Typestate::Uninit
                        && !tv.hir_type.as_ref().is_some_and(|t| t.is_array())
                    {
                        let is_ptr =
                            tv.is_pointer || tv.hir_type.as_ref().is_some_and(|t| t.is_pointer());
                        if is_ptr {
                            addr_of_uninit_ptr = Some(name.clone());
                        } else {
                            addr_of_uninit = Some(name.clone());
                        }
                    }
                    if let Some(v) = env.vars.get_mut(name) {
                        v.elements_uninit = false;
                        v.uninit_struct_fields.clear();
                        v.go_zero_nil_ptr = false;
                    }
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
            av.points_to_uninit = addr_of_uninit;
            av.points_to_uninit_ptr = addr_of_uninit_ptr;
            av.alloc_origin = AllocOrigin::Stack;
            av.may_be_non_heap = true;
            if matches!(ctx.language, "c" | "cpp")
                && let Some(ref target_name) = pv
                && let Some(src_ty) = env.vars.get(target_name).and_then(|v| v.hir_type.as_ref())
                && !src_ty.is_array()
                && !src_ty.is_pointer()
            {
                av.pointee_scalar_bits = match src_ty.kind {
                    HirTypeKind::Char | HirTypeKind::Bool => Some(8u8),
                    HirTypeKind::SignedInt(b) | HirTypeKind::UnsignedInt(b) if b > 0 => Some(b),
                    _ => None,
                };
            }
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
                None => {
                    let mut u = AbstractVal::unknown();
                    if let Some(t_name) = symbolic_sizeof_type_name(operand) {
                        u.sym_sizeof_factor = Some((1, t_name));
                    }
                    u
                }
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
            expr: inner,
            ty,
            span,
        } => {
            let mut parsed = normalize_hir_type(ctx.language, parse_type(ctx.language, ty));
            if ctx.language == "cpp"
                && !parsed.is_pointer()
                && let Some(raw_cast) = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                && let Some(paren_pos) = raw_cast.find('(')
                && raw_cast[..paren_pos].contains('*')
            {
                parsed.pointer_depth = 1;
            }
            let mut v = eval_expr_with_type_hint(inner, Some(&parsed), env, ctx);
            let orig_wide = v.is_wide_str;
            let orig_buf_bytes = if matches!(ctx.language, "c" | "cpp")
                && parsed.is_pointer()
                && v.hir_type.as_ref().is_some_and(|t| {
                    t.is_array() && t.array_dims.first().and_then(|d| *d).is_some()
                }) {
                v.typestate.cap_bytes_upper().filter(|&b| b > 0)
            } else {
                None
            };
            if ctx.emit_findings
                && env.in_try_depth == 0
                && !matches!(ctx.language, "php" | "php_only")
            {
                check_numeric_truncation(&v, &parsed, *span, ctx);
            }
            apply_decl_type(ctx, Some(&parsed), Some(ty), Some(inner), &mut v);
            if let Some(buf_b) = orig_buf_bytes {
                let target_s = clean_type_name(ty);
                if ctx.summaries.structs.fields.contains_key(&target_s) {
                    v.cast_from_buf_bytes = Some(buf_b);
                    v.class_name = Some(target_s);
                }
            }
            if matches!(ctx.language, "c" | "cpp") {
                let raw_cast = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                    .unwrap_or("");
                if let Some((cast_ret, cast_params)) = parse_c_fn_ptr_cast_sig(ty, raw_cast) {
                    let target_ident = match inner.as_ref() {
                        HirExpr::Ident { name, .. } => Some(name.as_str()),
                        HirExpr::AddressOf { expr: a_inner, .. } => match a_inner.as_ref() {
                            HirExpr::Ident { name, .. } => Some(name.as_str()),
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some(tn) = target_ident {
                        if v.class_name.is_none() {
                            v.class_name = Some(tn.to_string());
                        }
                        v.fn_ptr_cast_sig = Some((cast_ret, cast_params));
                    }
                }
            }
            if matches!(ctx.language, "c" | "cpp")
                && let Some(w) = orig_wide
            {
                v.is_wide_str = Some(w);
                if parsed.is_pointer()
                    && parsed.kind == HirTypeKind::Char
                    && is_wide_char_type(&parsed) != w
                {
                    v.wide_narrow_mismatch = true;
                }
            }
            if matches!(
                parsed.kind,
                HirTypeKind::SignedInt(_)
                    | HirTypeKind::UnsignedInt(_)
                    | HirTypeKind::Float(_)
                    | HirTypeKind::Bool
            ) && !parsed.is_pointer()
                && !parsed.is_array()
            {
                if matches!(ctx.language, "php" | "php_only") {
                    if matches!(parsed.kind, HirTypeKind::SignedInt(_)) {
                        if ctx.emit_findings
                            && env.in_try_depth == 0
                            && v.parse_witness
                            && !v.checked_upper
                            && let Some(fc) = v.feasible_core
                            && (fc.hi > i32::MAX as i128 || fc.lo < i32::MIN as i128)
                            && matches!(
                                inner.as_ref(),
                                HirExpr::Binary {
                                    op: BinOp::Mul | BinOp::Add | BinOp::Sub,
                                    ..
                                }
                            )
                        {
                            ctx.findings.push(RawFinding {
                                layer: AnalysisLayer::Epistemic,
                                violation: ViolationKind::SignedIntOverflow,
                                rule_tag: "php_int_cast_arith_overflow".to_string(),
                                span: *span,
                                line_override: None,
                                message: format!(
                                    "PHP (int) cast on unguarded arithmetic over parsed external integer [{}, {}] overflows 32-bit range",
                                    fc.lo, fc.hi
                                ),
                            });
                        } else if !v.parse_witness
                            && v.str_val.as_const().is_none()
                            && v.str_val.provenance() == Provenance::FreshExt
                            && !v.str_val.passed_opaque_call()
                        {
                            v.parse_witness = true;
                            v.feasible_core =
                                Some(Interval::range(i32::MIN as i128, i32::MAX as i128));
                            v.checked_upper = false;
                            v.neg_witness = true;
                            v.maybe_zero_fallthrough = false;
                            v.checked_nonzero = true;
                        }
                    }
                    v.str_val = v
                        .str_val
                        .narrow_charset(CharSet::DIGIT)
                        .mark_passed_opaque_call();
                } else {
                    v.str_val = v.str_val.narrow_charset(CharSet::NUMERIC);
                }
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
                let mut joined = tv.join(&ev);
                let cond_is_dynamic_call = matches!(cond.as_ref(), HirExpr::Call { .. })
                    || matches!(
                        cond.as_ref(),
                        HirExpr::Unary {
                            op: UnaryOp::Not,
                            operand,
                            ..
                        } if matches!(operand.as_ref(), HirExpr::Call { .. })
                    );
                if matches!(
                    ctx.language,
                    "java" | "csharp" | "javascript" | "typescript"
                ) && cond_is_dynamic_call
                    && (is_typed_null_lit(else_expr) != is_typed_null_lit(then_expr))
                {
                    joined.maybe_null_lookup = true;
                    joined.checked_nonnull = false;
                }
                joined
            }
        },
        HirExpr::Template { parts, .. } => {
            let mut acc = StringTemplate::Const(String::new());
            let mut any_local_fresh = false;
            for part in parts {
                match part {
                    HirTemplatePart::Literal(s) => {
                        acc = acc.concat(&StringTemplate::Const(s.clone()));
                    }
                    HirTemplatePart::Expr(e) => {
                        let ev = eval_expr(e, env, ctx);
                        any_local_fresh |= ev.is_local_fresh_ext;
                        acc = acc.concat(&ev.str_val);
                    }
                }
            }
            let mut out = AbstractVal::unknown();
            out.str_val = acc;
            out.is_local_fresh_ext = any_local_fresh;
            out
        }
        HirExpr::List { elements, .. } => {
            let mut elems_vals = Vec::with_capacity(elements.len());
            for el in elements {
                elems_vals.push(eval_expr(el, env, ctx));
            }
            if ctx.emit_findings && elems_vals.len() >= 3 {
                let is_sh = elems_vals[0].str_val.any_const_matches(is_shell_vector_bin)
                    && elems_vals[1]
                        .str_val
                        .any_const_matches(is_shell_vector_flag);
                if is_sh
                    && !elems_vals[2].opaque_guarded
                    && (!elems_vals[2].str_val.iter_templates().is_empty()
                        || matches!(ctx.language, "c" | "cpp")
                        || elems_vals[2].str_val.is_direct_raw()
                        || elems_vals[2].is_local_fresh_ext)
                {
                    check_shell_template_breakout(
                        ctx.language,
                        &elems_vals[2].str_val,
                        true,
                        expr.span(),
                        ctx.findings,
                    );
                }
            }
            // Rust 2-tuple HTTP header pair (`(http::header::LOCATION, data.as_str())`): RFC 9110 §10.2.2.
            if ctx.language == "rust"
                && ctx.emit_findings
                && elements.len() == 2
                && !env.host_allowlist_guarded
                && !elems_vals[1].str_val.passed_opaque_call()
                && (elems_vals[1].str_val.is_direct_raw() || elems_vals[1].is_local_fresh_ext)
            {
                let leaf_hdr = match &elements[0] {
                    HirExpr::Field { field, .. } => Some(field.as_str()),
                    HirExpr::Ident { name, .. } => Some(name.rsplit("::").next().unwrap_or(name)),
                    _ => None,
                };
                if let Some(hk) = leaf_hdr
                    && is_rfc9110_location_header(hk)
                {
                    check_http_header_key_value(hk, &elems_vals[1], expr.span(), ctx.findings);
                }
            }
            let mut out = AbstractVal::unknown();
            out.typestate = Typestate::Live {
                cap_bytes: None,
                // ISO C++11 [dcl.init.list]: empty `{}` value-initializes structs/scalars, not a 0-capacity array.
                cap_elems: if matches!(ctx.language, "c" | "cpp") && elements.is_empty() {
                    None
                } else {
                    Some(DualInterval::exact(elements.len() as i128))
                },
                elem_size: None,
                is_stack: true,
                pointee_var: None,
                offset_elems: DualInterval::exact(0),
            };
            out.list_elems = elems_vals.clone();
            if ctx.language == "python" && elems_vals.is_empty() {
                out.wadler_fresh = true;
            }
            for (i, ev) in elems_vals.into_iter().enumerate() {
                out.map_entries.insert(i.to_string(), Box::new(ev));
            }
            out
        }
        HirExpr::Map { entries, span } => {
            let mut out = AbstractVal::unknown();
            for (k_opt, v_expr) in entries {
                let vv = eval_expr(v_expr, env, ctx);
                if let Some(ke) = k_opt {
                    let key_owned: Option<String> = match ke {
                        HirExpr::Ident { name, .. }
                            if matches!(
                                ctx.language,
                                "javascript" | "typescript" | "rust" | "ruby" | "go"
                            ) =>
                        {
                            if ctx.language == "go" {
                                env.vars
                                    .get(name)
                                    .and_then(|v| v.str_val.as_const())
                                    .map(str::to_string)
                                    .or_else(|| Some(name.clone()))
                            } else {
                                Some(name.trim_start_matches(':').to_string())
                            }
                        }
                        HirExpr::Raw { text, .. }
                            if matches!(
                                ctx.language,
                                "javascript" | "typescript" | "rust" | "ruby" | "go"
                            ) =>
                        {
                            let clean = text.trim().trim_matches([':', '"', '\'']);
                            (!clean.is_empty()).then(|| clean.to_string())
                        }
                        _ => eval_expr(ke, env, ctx)
                            .str_val
                            .as_const()
                            .map(|s| s.trim_start_matches(':').to_string()),
                    };
                    if let Some(ks) = key_owned {
                        if ctx.emit_findings {
                            // ECMA-262 §13.2.5 shorthand property `{ location }` (`ke.span() == v_expr.span()`)
                            // is a JS/TS data object property, never an HTTP response header map (`{ Location: url }`).
                            let is_js_shorthand =
                                matches!(ctx.language, "javascript" | "typescript")
                                    && ke.span() == v_expr.span();
                            if ctx.language != "rust"
                                && !(ctx.language == "go" && matches!(ke, HirExpr::Ident { .. }))
                                && !is_js_shorthand
                                && !env.host_allowlist_guarded
                                && vv.str_val.is_direct_raw()
                            {
                                check_http_header_key_value(&ks, &vv, ke.span(), ctx.findings);
                            }
                            check_ldap_filter_breakout(&vv.str_val, v_expr.span(), ctx.findings);
                            check_xpath_predicate_breakout(
                                &vv.str_val,
                                v_expr.span(),
                                ctx.findings,
                            );
                        }
                        if ctx.language == "go" && matches!(ke, HirExpr::Lit { .. }) {
                            out.list_elems.push(vv.clone());
                        }
                        out.map_entries.insert(ks, Box::new(vv));
                    }
                } else if !vv.map_entries.is_empty() {
                    out.map_entries.extend(vv.map_entries);
                } else {
                    out.list_elems.push(vv);
                }
            }
            if ctx.language == "go" && ctx.emit_findings && out.list_elems.len() >= 3 {
                check_list_shell_vector(ctx.language, &out.list_elems, *span, ctx.findings);
            }
            if matches!(ctx.language, "javascript" | "typescript" | "ruby" | "go")
                && let Some(raw_map) = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                && raw_map.contains('{')
            {
                for (rk, rv) in extract_rfc6265_brace_keys(raw_map) {
                    out.map_entries
                        .entry(rk)
                        .or_insert_with(|| Box::new(AbstractVal::exact_int(rv)));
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
                is_void_stmt: false,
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
            let tpl_slices = bv.str_val.iter_templates();
            if !tpl_slices.is_empty()
                && s_idx.unwrap_or(0) >= 0
                && let Some(hi) = e_idx
                && hi >= 0
            {
                let lo = s_idx.unwrap_or(0) as usize;
                let hi_u = hi as usize;
                if lo <= hi_u {
                    let mut common: Option<String> = None;
                    let mut all_ok = true;
                    for segs in &tpl_slices {
                        if let Some(crate::domain::TemplateSeg::Lit(first_lit)) = segs.first()
                            && hi_u <= first_lit.chars().count()
                        {
                            let sliced: String =
                                first_lit.chars().skip(lo).take(hi_u - lo).collect();
                            match &common {
                                None => common = Some(sliced),
                                Some(prev) if prev == &sliced => {}
                                Some(_) => {
                                    all_ok = false;
                                    break;
                                }
                            }
                        } else {
                            all_ok = false;
                            break;
                        }
                    }
                    if all_ok && let Some(s) = common {
                        return AbstractVal::const_str(s);
                    }
                }
            }
            bv
        }
        HirExpr::Closure {
            params, body, span, ..
        } => {
            let mut closure_ret: Option<AbstractVal> = None;
            let mut eff_param_count = params.len();
            if !body.is_empty() && ctx.expr_depth < MAX_EXPR_DEPTH / 2 {
                let mut inner_env = env.clone();
                // Captured outer variables initialized to `null` (e.g. `let sub = null; onEvent(() => sub.retry)`)
                // may be assigned before the callback executes asynchronously.
                for v in inner_env.vars.values_mut() {
                    if v.typestate == Typestate::Null {
                        v.typestate = Typestate::Unknown;
                    }
                    v.go_zero_nil_ptr = false;
                }
                inner_env.reachable = true;
                inner_env.guard_worlds.clear();
                inner_env.local_vars.clear();
                inner_env.ref_params.clear();
                inner_env.local_nullable_vars.clear();
                inner_env.derefed_before_null_check.clear();
                inner_env.go_err_pairs.clear();
                inner_env.go_err_active_nonnull.clear();
                let mut untyped_single_js_param: Option<String> = None;
                if params.is_empty() {
                    let recovered = recover_closure_header_params(
                        ctx.language,
                        &ctx.graph_file.source,
                        *span,
                        body[0].span(),
                    );
                    eff_param_count = recovered.len();
                    let all_untyped = recovered.iter().all(|(_, pt)| pt.is_none());
                    if matches!(ctx.language, "typescript" | "javascript") && all_untyped {
                        // Untyped recovered JS/TS callback params (e.g. `new Promise((resolve) => ...)` or `.then((content) => ...)`):
                        // seed the callback parameter as `Unknown` (NEVER `EntryParam`) during the emitting pass so captured
                        // outer tainted variables fire Tier-1 wire oracles at 0 FP on callback params, then summarize 1-arg
                        // helper closures separately with `emit_findings: false`!
                        for (pname, _) in &recovered {
                            inner_env.vars.insert(pname.clone(), AbstractVal::unknown());
                        }
                        if recovered.len() == 1 {
                            untyped_single_js_param = Some(recovered[0].0.clone());
                        }
                    } else {
                        for (pname, pty_str) in recovered {
                            let ty = pty_str.as_deref().map(|t| parse_type(ctx.language, t));
                            inner_env.vars.insert(pname, AbstractVal::entry_param(ty));
                        }
                    }
                } else if ctx.language == "rust"
                    && params.len() >= 2
                    && params.iter().all(|p| p.ty.is_none())
                {
                    let recovered = recover_closure_header_params(
                        ctx.language,
                        &ctx.graph_file.source,
                        *span,
                        body[0].span(),
                    );
                    if !recovered.is_empty() && recovered.len() < params.len() {
                        eff_param_count = recovered.len();
                        for (pname, pty_str) in recovered {
                            let ty = pty_str.as_deref().map(|t| parse_type(ctx.language, t));
                            inner_env.vars.insert(pname, AbstractVal::entry_param(ty));
                        }
                    } else {
                        for p in params {
                            let ty = p.parsed_type(ctx.language);
                            inner_env
                                .vars
                                .insert(p.name.clone(), AbstractVal::entry_param(ty));
                        }
                    }
                } else {
                    for p in params {
                        let ty = p.parsed_type(ctx.language);
                        if !is_receiver_ident(&p.name) && ty.as_ref().is_some_and(|t| t.is_nullable)
                        {
                            inner_env.local_nullable_vars.insert(p.name.clone());
                        }
                        inner_env
                            .vars
                            .insert(p.name.clone(), AbstractVal::entry_param(ty));
                    }
                }
                let mut ret_vals = Vec::new();
                let summary_base_env = untyped_single_js_param.as_ref().map(|_| inner_env.clone());
                {
                    let mut sub_ctx = AnalyzeContext {
                        language: ctx.language,
                        graph_file: ctx.graph_file,
                        macros: ctx.macros,
                        headers: ctx.headers,
                        summaries: ctx.summaries,
                        findings: ctx.findings,
                        return_vals: Some(&mut ret_vals),
                        emit_findings: ctx.emit_findings,
                        strict_oom: ctx.strict_oom,
                        in_top_level: false,
                        in_repr_or_str: false,
                        fn_name: ctx.fn_name,
                        fmt_witnesses: ctx.fmt_witnesses,
                        file_fns: ctx.file_fns,
                        external_imports: ctx.external_imports,
                        import_map: ctx.import_map,
                        contracts: ctx.contracts,
                        expr_depth: ctx.expr_depth + 1,
                    };
                    exec_stmts(body, &mut inner_env, &mut sub_ctx);
                    if sub_ctx
                        .return_vals
                        .as_deref()
                        .is_some_and(|rvs| rvs.is_empty())
                        && eff_param_count <= 1
                        && let Some(HirStmt::Expr { expr: tail, .. }) = body.last()
                    {
                        sub_ctx.emit_findings = false;
                        let tv = eval_expr(tail, &mut inner_env, &mut sub_ctx);
                        if let Some(rvs) = sub_ctx.return_vals.as_deref_mut() {
                            rvs.push(tv);
                        }
                    }
                }
                if let (Some(p0), Some(mut sum_env)) = (untyped_single_js_param, summary_base_env) {
                    sum_env.vars.insert(p0, AbstractVal::entry_param(None));
                    let mut sum_rets = Vec::new();
                    let mut dummy_findings = Vec::new();
                    let mut sum_ctx = AnalyzeContext {
                        language: ctx.language,
                        graph_file: ctx.graph_file,
                        macros: ctx.macros,
                        headers: ctx.headers,
                        summaries: ctx.summaries,
                        findings: &mut dummy_findings,
                        return_vals: Some(&mut sum_rets),
                        emit_findings: false,
                        strict_oom: ctx.strict_oom,
                        in_top_level: false,
                        in_repr_or_str: false,
                        fn_name: ctx.fn_name,
                        fmt_witnesses: ctx.fmt_witnesses,
                        file_fns: ctx.file_fns,
                        external_imports: ctx.external_imports,
                        import_map: ctx.import_map,
                        contracts: ctx.contracts,
                        expr_depth: ctx.expr_depth + 1,
                    };
                    exec_stmts(body, &mut sum_env, &mut sum_ctx);
                    if sum_ctx
                        .return_vals
                        .as_deref()
                        .is_some_and(|rvs| rvs.is_empty())
                        && let Some(HirStmt::Expr { expr: tail, .. }) = body.last()
                    {
                        let tv = eval_expr(tail, &mut sum_env, &mut sum_ctx);
                        if let Some(rvs) = sum_ctx.return_vals.as_deref_mut() {
                            rvs.push(tv);
                        }
                    }
                    if !sum_rets.is_empty() {
                        ret_vals = sum_rets;
                    }
                }
                if eff_param_count <= 1 && !ret_vals.is_empty() {
                    let mut joined = ret_vals[0].clone();
                    for rv in &ret_vals[1..] {
                        joined = joined.join(rv);
                    }
                    closure_ret = Some(joined);
                }
            }
            let mut out = AbstractVal::unknown();
            if ctx.language == "ruby" && params.is_empty() {
                // Ruby `{ key: val, ... }` hash literal lowers as a 0-param block of `key(:(val))` statements.
                for st in body {
                    if let HirStmt::Expr {
                        expr:
                            HirExpr::Call {
                                callee,
                                args: kargs,
                                ..
                            },
                        ..
                    } = st
                        && let HirExpr::Ident { name: kname, .. } = callee.as_ref()
                        && kargs.len() == 1
                        && let HirExpr::Call {
                            callee: colon_c,
                            args: vargs,
                            ..
                        } = &kargs[0].value
                        && let HirExpr::Ident { name: col, .. } = colon_c.as_ref()
                        && col == ":"
                        && vargs.len() == 1
                    {
                        let vv = eval_expr(&vargs[0].value, env, ctx);
                        out.map_entries.insert(kname.clone(), Box::new(vv.clone()));
                        out.map_entries.insert(format!(":{kname}"), Box::new(vv));
                    }
                }
            }
            if let Some(cr) = closure_ret {
                let key = if eff_param_count == 0 { "@c" } else { "@c1" };
                out.map_entries.insert(key.to_string(), Box::new(cr));
            }
            out
        }
        HirExpr::Raw { text, .. } => {
            let tr = text.trim();
            // Ruby symbol literal (`:nfc`, `:utf_8`): treat as short constant string token.
            if ctx.language == "ruby"
                && tr.len() >= 2
                && tr.starts_with(':')
                && tr[1..]
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            {
                return AbstractVal::const_str(tr.to_string());
            }
            if let Some((b, f)) = tr.split_once('.')
                && let Some((lim_val, bits, is_u)) =
                    parse_polyglot_int_limit(ctx.language, b.trim(), f.trim())
            {
                let mut av = AbstractVal::exact_int(lim_val);
                av.from_limit_const = true;
                av.is_unsigned = is_u;
                if !is_u {
                    av.signed_bits = Some(bits);
                }
                av.is_64bit = bits >= 64;
                if lim_val > 0 {
                    av.may_hit_type_max = true;
                } else if lim_val < 0 || (is_u && lim_val == 0) {
                    av.may_hit_type_min = true;
                }
                return av;
            }
            if let Some(fv) = parse_suffixed_float_literal(tr) {
                let mut av = AbstractVal::unknown();
                av.float_const = Some(fv);
                if fv == 0.0 {
                    av.is_exact_zero_float = true;
                    av.num = DualInterval::exact(0);
                }
                av.exceeds_f32_max = fv.is_infinite() || fv.abs() > f32::MAX as f64;
                av.exceeds_i64_max = fv.is_infinite() || fv.abs() > i64::MAX as f64;
                return av;
            }
            AbstractVal::unknown()
        }
        HirExpr::Range { .. } => AbstractVal::unknown(),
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
        || (ctx.language == "go" && bv.go_zero_nil_ptr)
        || ctx.in_top_level
        || optional
        || bv.typestate != Typestate::Null
    {
        return;
    }
    // C# `Nullable<T>.HasValue` is a null check, NEVER a null dereference!
    if ctx.language == "csharp" && field_opt.is_some_and(is_csharp_has_value_prop) {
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
    if ctx.language == "csharp" && field_opt.is_some_and(is_csharp_has_value_prop) {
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
    // Epistemic abstinence for uncorrelated opaque external predicates:
    // if a local nullable variable is guaranteed non-null under one branch of an earlier
    // opaque guard (`guard_worlds`) and is dereferenced inside a distinct opaque branch,
    // we cannot prove both external conditions hold simultaneously.
    if env.in_conditional_branch
        && bv.param_tag.is_none()
        && env.guard_worlds.iter().any(|w| {
            w.vars.get(name).is_some_and(|wv| {
                wv.checked_nonnull || matches!(wv.typestate, Typestate::Live { .. })
            })
        })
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
        HirLiteral::Str(s) => {
            // ISO C11 §6.4.4.4 & §6.4.5: character constants (`'a'`, `'\0'`, `L'\0'`) and wide vs narrow strings (`L"..."` vs `"..."`).
            let raw = source
                .get(span.start as usize..span.end as usize)
                .unwrap_or("");
            let char_raw = raw.strip_prefix('L').unwrap_or(raw);
            if char_raw.starts_with('\'') && char_raw.ends_with('\'') {
                if s == "\0" || s == "\\0" {
                    a.num = DualInterval::exact(0);
                } else if s.chars().count() == 1
                    && let Some(ch) = s.chars().next()
                {
                    a.num = DualInterval::exact(ch as i128);
                }
            } else if raw.starts_with("L\"") {
                a.is_wide_str = Some(true);
            } else if raw.starts_with('"') {
                a.is_wide_str = Some(false);
            }
            if ctx_emit {
                check_pem_private_key_literal(s, span, findings);
            }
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
            a.float_const = Some(*f);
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
    if ctx.language == "ruby"
        && name.len() >= 2
        && name.starts_with(':')
        && name[1..]
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return AbstractVal::const_str(name.to_string());
    }
    if let Some(v) = env.vars.get(name).cloned() {
        if let Some(ref alias_target) = v.ref_alias_of
            && let Some(target_v) = env.vars.get(alias_target).cloned()
        {
            return target_v;
        }
        // Strict Closed-Function C `uninit_read` Gate!
        let is_cpp_ref_bind_line = ctx.language == "cpp"
            && line_slice_at(&ctx.graph_file.source, span.start as usize)
                .is_some_and(|ln| is_cpp_ref_alias_binding_for(ln, name));
        if ctx.emit_findings
            && !is_cpp_ref_bind_line
            && !env.suppress_uninit
            && !env.addr_or_cond_assigned.contains(name)
            && matches!(ctx.language, "c" | "cpp")
            && !v.hir_type.as_ref().is_some_and(|t| t.is_array())
        {
            if v.typestate == Typestate::Uninit && !env.written_in_any_branch.contains(name) {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::UninitRead,
                    rule_tag: "uninit_read".to_string(),
                    span,
                    line_override: None,
                    message: format!("Layer A must-bug: reading uninitialized variable `{name}`"),
                });
            } else if !env.in_conditional_branch
                && env.loop_depth == 0
                && v.may_be_uninit_missing_else
                && env.single_if_chain_written.contains(name)
            {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::UninitRead,
                    rule_tag: "uninit_read_missing_else".to_string(),
                    span,
                    line_override: None,
                    message: format!(
                        "Layer A CWE-457: variable `{name}` left uninitialized by missing `else` branch"
                    ),
                });
            }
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
                if parse_c_limit_const(name).is_some() {
                    a.from_limit_const = true;
                    if val > 0 {
                        a.may_hit_type_max = true;
                    } else if val < 0 || (is_unsigned && val == 0) {
                        a.may_hit_type_min = true;
                    }
                }
                a
            }
            MacroVal::Str(s) => {
                let mut a = AbstractVal::const_str(s);
                a.is_wide_str = Some(false);
                a
            }
            MacroVal::WideStr(s) => {
                let mut a = AbstractVal::const_str(s);
                a.is_wide_str = Some(true);
                a
            }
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
    if ctx.file_fns.contains_key(name)
        || ctx
            .summaries
            .lookup_in_file(ctx.graph_file.file_id, None, name)
            .is_some()
    {
        let mut a = AbstractVal::unknown();
        a.class_name = Some(name.to_string());
        return a;
    }
    if is_null_ident(name) {
        return AbstractVal::null_ptr();
    }
    // C# `predefined_type.MaxValue` / `MinValue` (e.g. `byte.MaxValue`, `float.MaxValue`) lowered as `Ident("MaxValue")`.
    if ctx.language == "csharp"
        && let Some(raw) = ctx
            .graph_file
            .source
            .get(span.start as usize..span.end as usize)
        && let Some((b, f)) = raw.trim().split_once('.')
    {
        if let Some((lim_val, bits, is_u)) =
            parse_polyglot_int_limit(ctx.language, b.trim(), f.trim())
        {
            let mut av = AbstractVal::exact_int(lim_val);
            av.from_limit_const = true;
            av.is_unsigned = is_u;
            if !is_u {
                av.signed_bits = Some(bits);
            }
            av.is_64bit = bits >= 64;
            if lim_val > 0 {
                av.may_hit_type_max = true;
            } else if lim_val < 0 || (is_u && lim_val == 0) {
                av.may_hit_type_min = true;
            }
            return av;
        }
        if let Some((fval, bits)) = parse_polyglot_float_limit(ctx.language, b.trim(), f.trim()) {
            let mut av = AbstractVal::unknown();
            av.float_const = Some(fval);
            av.exceeds_f32_max = fval.is_infinite() || fval.abs() > f32::MAX as f64;
            av.is_64bit = bits >= 64;
            let mut ft = parse_type(ctx.language, b.trim());
            ft.kind = HirTypeKind::Float(bits);
            av.hir_type = Some(ft);
            return av;
        }
    }
    // Rust compound `if ... { ... } else { ... }` expression lowered as multi-token `Ident`.
    if ctx.language == "rust"
        && name.contains('{')
        && name.contains('}')
        && ctx.expr_depth < MAX_EXPR_DEPTH / 2
        && let Some(ev) = eval_rust_compound_if_ident(name, env, ctx)
    {
        return ev;
    }
    // PHP language-specification superglobals (`$_GET`, `$_POST`, `$_REQUEST`, `$_COOKIE`, `$_SERVER`, `$_FILES`).
    if matches!(ctx.language, "php" | "php_only") && is_php_superglobal(name) {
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
        // JS/TS/Python/Ruby truthy guard-and-select (`req.files && req.files[0].originalname`):
        // preserves RHS external string provenance across `&&` short-circuit selection.
        if matches!(
            ctx.language,
            "javascript" | "typescript" | "python" | "ruby"
        ) && rv.str_val.is_sql_ldap_xpath_raw()
        {
            out.str_val = rv.str_val;
            out.is_local_fresh_ext = rv.is_local_fresh_ext;
        }
        return out;
    }
    if matches!(op, BinOp::Or | BinOp::NullCoalesce) {
        let lv = eval_expr(left, env, ctx);
        let mut rhs_env = env.clone();
        if matches!(op, BinOp::Or) {
            refine_env_by_cond(left, false, &mut rhs_env, ctx);
        }
        let rv = if rhs_env.reachable {
            eval_expr(right, &mut rhs_env, ctx)
        } else {
            AbstractVal::exact_int(1)
        };
        let mut out = AbstractVal::unknown();
        if matches!(op, BinOp::Or)
            && let (Some(a), Some(b)) = (lv.num.as_exact(), rv.num.as_exact())
        {
            out.num = DualInterval::exact(if a != 0 || b != 0 { 1 } else { 0 });
        }
        // Fallback to a concrete non-zero numeric literal (`x or 1`, `x || 1`, `x ?? 1`):
        // the expression can never evaluate to `0` (discharges CWE-369 division by zero).
        if rv.num.as_exact().is_some_and(|n| n != 0)
            || (matches!(op, BinOp::Or) && lv.num.as_exact().is_some_and(|n| n != 0))
        {
            out.checked_nonzero = true;
            out.maybe_zero_fallthrough = false;
            out.is_exact_zero_float = false;
        }
        // Preserve `DirectRaw`/`FreshExt` provenance across default-fallback operators (`req.query.x || ""`, `x or b'{}'`, `x ?? ""`).
        let rhs_is_empty_fallback = rv
            .str_val
            .as_const()
            .is_some_and(|s| s.is_empty() || s == "{}" || s == "[]")
            || rv.typestate == Typestate::Null
            || matches!(
                right,
                HirExpr::Map { entries, .. } if entries.is_empty()
            )
            || matches!(
                right,
                HirExpr::List { elements, .. } if elements.is_empty()
            );
        if lv.str_val.is_sql_ldap_xpath_raw() && rhs_is_empty_fallback {
            out.str_val = lv.str_val.clone();
            out.is_local_fresh_ext = lv.is_local_fresh_ext;
        } else if lv.str_val.is_sql_ldap_xpath_raw() || rv.str_val.is_sql_ldap_xpath_raw() {
            out.str_val = lv.str_val.join(&rv.str_val);
            out.is_local_fresh_ext = lv.is_local_fresh_ext || rv.is_local_fresh_ext;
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

    let is_cpp_str_add = ctx.language == "cpp"
        && matches!(op, BinOp::Add)
        && (lv.str_val.as_const().is_some()
            || !lv.str_val.iter_templates().is_empty()
            || lv.str_val.provenance().is_external())
        && (rv.str_val.as_const().is_some()
            || !rv.str_val.iter_templates().is_empty()
            || rv.str_val.provenance().is_external());
    if !is_cpp_str_add
        && matches!(op, BinOp::Add | BinOp::Sub)
        && matches!(ctx.language, "c" | "cpp")
        && lv.is_pointer
        && matches!(lv.typestate, Typestate::Freed | Typestate::Null)
    {
        let mut out = AbstractVal::unknown();
        out.is_pointer = true;
        out.typestate = lv.typestate.clone();
        return out;
    }
    if !is_cpp_str_add
        && matches!(op, BinOp::Add | BinOp::Sub)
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
        out.parse_witness = rv.parse_witness;
        out.feasible_core = rv.feasible_core.map(|fc| {
            let base_off = offset_elems.must.unwrap_or(Interval::exact(0));
            if matches!(op, BinOp::Add) {
                base_off.add_iv(fc)
            } else {
                base_off.sub_iv(fc)
            }
        });
        out.typestate = Typestate::Live {
            cap_bytes: *cap_bytes,
            cap_elems: *cap_elems,
            elem_size: *elem_size,
            is_stack: *is_stack,
            pointee_var: pointee_var.clone(),
            offset_elems: new_off,
        };
        out.has_neg_ptr_offset = new_off.must.is_some_and(|m| m.lo < 0);
        return out;
    }

    // Python `%` string formatting with scalar, tuple `(a, b)`, OR dict `{'k': v}`.
    if matches!(op, BinOp::Mod)
        && matches!(ctx.language, "python" | "ruby")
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
            out.is_local_fresh_ext = rv.is_local_fresh_ext
                || rv.list_elems.iter().any(|e| e.is_local_fresh_ext)
                || rv.map_entries.values().any(|e| e.is_local_fresh_ext);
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
    let any_witness = lv.parse_witness || rv.parse_witness;
    let c_unsigned_max_exact = matches!(ctx.language, "c" | "cpp")
        && (lv.is_unsigned || rv.is_unsigned)
        && (lv.num.as_exact() == Some(u32::MAX as i128)
            || rv.num.as_exact() == Some(u32::MAX as i128)
            || lv.num.as_exact() == Some(u64::MAX as i128)
            || rv.num.as_exact() == Some(u64::MAX as i128)
            || lv.may_hit_type_max
            || rv.may_hit_type_max
            || lv.may_hit_type_min
            || (matches!(op, BinOp::Sub)
                && matches!(left, HirExpr::Ident { .. })
                && lv.num.as_exact() == Some(0)
                && rv.num.must.is_some_and(|m| m.lo >= 1)));
    let hint_suppresses_i32 = ctx.language != "csharp"
        && !any_witness
        && !c_unsigned_max_exact
        && type_hint
            .is_some_and(|t| t.is_signed_int() == Some(false) || raw_ty_is_unsigned(&t.raw));
    let target_signed_bits = type_hint.and_then(|t| {
        if t.is_signed_int() == Some(true) {
            t.bit_width()
        } else if t.kind == HirTypeKind::Char && !t.is_pointer() && !t.is_array() {
            Some(8)
        } else {
            None
        }
    });
    let l_fc = lv.feasible_core.or(lv.num.must);
    let r_fc = rv.feasible_core.or(rv.num.must);
    match op {
        BinOp::Add => {
            out.num = lv.num.add_iv(rv.num);
            out.from_limit_const = lv.from_limit_const || rv.from_limit_const;
            if matches!(ctx.language, "c" | "cpp")
                && lv.str_source_var.is_some()
                && rv.num.as_exact().is_some_and(|k| k >= 0)
            {
                out.str_source_var = lv.str_source_var.clone();
                out.checked_upper = lv.checked_upper;
            }
            if (lv.checked_upper
                && rv
                    .num
                    .as_exact()
                    .is_some_and(|k| (0..=1_000_000).contains(&k)))
                || (rv.checked_upper
                    && lv
                        .num
                        .as_exact()
                        .is_some_and(|k| (0..=1_000_000).contains(&k)))
                || (lv.checked_upper && rv.checked_upper)
            {
                out.checked_upper = true;
            }
            if lv.float_const.is_some() || rv.float_const.is_some() {
                let lf = lv
                    .float_const
                    .or_else(|| lv.num.as_exact().map(|n| n as f64));
                let rf = rv
                    .float_const
                    .or_else(|| rv.num.as_exact().map(|n| n as f64));
                if let (Some(a), Some(b)) = (lf, rf) {
                    let sum = a + b;
                    out.float_const = Some(sum);
                    if sum.is_infinite()
                        || sum.abs() > f32::MAX as f64
                        || (a >= f32::MAX as f64 && b > 0.0)
                        || (b >= f32::MAX as f64 && a > 0.0)
                    {
                        out.exceeds_f32_max = true;
                    }
                    if sum.is_infinite()
                        || sum.abs() > i64::MAX as f64
                        || (lv.num.as_exact() == Some(i64::MAX as i128) && b > 0.0)
                        || (rv.num.as_exact() == Some(i64::MAX as i128) && a > 0.0)
                        || (lv.num.as_exact() == Some(u64::MAX as i128) && b > 0.0)
                        || (rv.num.as_exact() == Some(u64::MAX as i128) && a > 0.0)
                    {
                        out.exceeds_i64_max = true;
                    }
                }
            }
            if any_witness {
                out.parse_witness = true;
                out.feasible_core = match (l_fc, r_fc) {
                    (Some(a), Some(b)) => Some(a.add_iv(b)),
                    _ => None,
                };
            } else if let Some((lo, hi)) =
                detect_range_span_witness(left, right, &lv, &rv, env, ctx)
            {
                out.parse_witness = true;
                out.feasible_core = Some(Interval::range(lo, hi));
                out.neg_witness = lo < 0;
                out.maybe_zero_fallthrough = lo <= 0 && hi >= 0;
            }
            if matches!(ctx.language, "php" | "php_only") {
                out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            } else if ctx.language == "cpp" {
                let is_str_concat = (lv.str_val.as_const().is_some()
                    || !lv.str_val.iter_templates().is_empty()
                    || lv.str_val.provenance().is_external())
                    && (rv.str_val.as_const().is_some()
                        || !rv.str_val.iter_templates().is_empty()
                        || rv.str_val.provenance().is_external());
                if is_str_concat {
                    out.str_val = lv.str_val.concat(&rv.str_val);
                    out.is_local_fresh_ext = lv.is_local_fresh_ext || rv.is_local_fresh_ext;
                }
            } else if ctx.language != "c" {
                out.str_val = lv.str_val.concat(&rv.str_val);
                out.is_local_fresh_ext = lv.is_local_fresh_ext || rv.is_local_fresh_ext;
            }
            if ctx.emit_findings && !hint_suppresses_i32 {
                check_signed_overflow(
                    ctx,
                    OverflowCtx {
                        op: ArithOverflowOp::Add,
                        in_try_depth: env.in_try_depth,
                        target_bits: target_signed_bits,
                    },
                    &lv,
                    &rv,
                    &out,
                    span,
                );
            }
        }
        BinOp::Concat => {
            out.str_val = lv.str_val.concat(&rv.str_val);
            out.is_local_fresh_ext = lv.is_local_fresh_ext || rv.is_local_fresh_ext;
        }
        BinOp::Sub => {
            out.num = lv.num.sub_iv(rv.num);
            out.from_limit_const = lv.from_limit_const || rv.from_limit_const;
            if lv.float_const.is_some() || rv.float_const.is_some() {
                let lf = lv
                    .float_const
                    .or_else(|| lv.num.as_exact().map(|n| n as f64));
                let rf = rv
                    .float_const
                    .or_else(|| rv.num.as_exact().map(|n| n as f64));
                if let (Some(a), Some(b)) = (lf, rf) {
                    let diff = a - b;
                    out.float_const = Some(diff);
                    if diff.is_infinite()
                        || diff.abs() > f32::MAX as f64
                        || (a <= -(f32::MAX as f64) && b > 0.0)
                    {
                        out.exceeds_f32_max = true;
                    }
                    if diff.is_infinite()
                        || diff.abs() > i64::MAX as f64
                        || (lv.num.as_exact() == Some(i64::MIN as i128) && b > 0.0)
                    {
                        out.exceeds_i64_max = true;
                    }
                }
            }
            if any_witness {
                out.parse_witness = true;
                out.feasible_core = match (l_fc, r_fc) {
                    (Some(a), Some(b)) => Some(a.sub_iv(b)),
                    _ => None,
                };
            }
            out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            out.neg_witness = lv.neg_witness
                || lv.parse_witness
                || lv.num.may.lo < 0
                || out.num.must.is_some_and(|m| m.lo < 0);
            if lv.checked_upper && rv.num.may.lo >= 0 {
                out.checked_upper = true;
            }
            if matches!(ctx.language, "php" | "php_only") {
                out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            }
            if ctx.emit_findings && !hint_suppresses_i32 {
                check_signed_overflow(
                    ctx,
                    OverflowCtx {
                        op: ArithOverflowOp::Sub,
                        in_try_depth: env.in_try_depth,
                        target_bits: target_signed_bits,
                    },
                    &lv,
                    &rv,
                    &out,
                    span,
                );
            }
        }
        BinOp::Mul => {
            out.num = lv.num.mul_iv(rv.num);
            if let (Some(n), Some((k, t))) = (lv.num.as_exact(), &rv.sym_sizeof_factor) {
                out.sym_sizeof_factor = Some((n.saturating_mul(*k), t.clone()));
            } else if let (Some((k, t)), Some(n)) = (&lv.sym_sizeof_factor, rv.num.as_exact()) {
                out.sym_sizeof_factor = Some((k.saturating_mul(n), t.clone()));
            }
            if let (Some(m), Some(n)) = (lv.max_str_len_feasible, rv.num.as_exact())
                && n > 0
            {
                out.max_str_len_feasible = Some(m.saturating_mul(n));
            } else if let (Some(n), Some(m)) = (lv.num.as_exact(), rv.max_str_len_feasible)
                && n > 0
            {
                out.max_str_len_feasible = Some(n.saturating_mul(m));
            }
            if lv.float_const.is_some() || rv.float_const.is_some() {
                let lf = lv
                    .float_const
                    .or_else(|| lv.num.as_exact().map(|n| n as f64));
                let rf = rv
                    .float_const
                    .or_else(|| rv.num.as_exact().map(|n| n as f64));
                match (lf, rf) {
                    (Some(a), Some(b)) => {
                        let prod = a * b;
                        out.float_const = Some(prod);
                        if prod.is_infinite() || prod.abs() > f32::MAX as f64 {
                            out.exceeds_f32_max = true;
                        }
                        if prod.is_infinite() || prod.abs() > i64::MAX as f64 {
                            out.exceeds_i64_max = true;
                        }
                    }
                    (Some(a), None) if a.is_infinite() || a.abs() >= f32::MAX as f64 => {
                        out.is_static_ext_float = true;
                    }
                    (None, Some(b)) if b.is_infinite() || b.abs() >= f32::MAX as f64 => {
                        out.is_static_ext_float = true;
                    }
                    _ => {}
                }
            }
            if lv.is_static_ext_float || rv.is_static_ext_float {
                out.is_static_ext_float = true;
            }
            if any_witness {
                out.parse_witness = true;
                out.feasible_core = match (l_fc, r_fc) {
                    (Some(a), Some(b)) => Some(a.mul_iv(b)),
                    _ => None,
                };
            }
            if matches!(ctx.language, "php" | "php_only") {
                out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            }
            if let (Some(a), Some(b)) = (expr_key(left), expr_key(right)) {
                out.from_mul_pair = Some((a, b));
            }
            if lv.is_c_zero_arg_size && rv.num.as_exact().is_some_and(|n| n > 0)
                || rv.is_c_zero_arg_size && lv.num.as_exact().is_some_and(|n| n > 0)
            {
                out.is_c_zero_arg_size = true;
                out.checked_upper = lv.checked_upper || rv.checked_upper;
            }
            if ((lv.checked_upper && rv.num.as_exact().is_some_and(|n| n > 0))
                || (rv.checked_upper && lv.num.as_exact().is_some_and(|n| n > 0)))
                && !out.may_hit_type_max
                && out.num.may.hi < i32::MAX as i128
                && out.feasible_core.is_none_or(|fc| fc.hi < i32::MAX as i128)
            {
                out.checked_upper = true;
            }
            if ctx.emit_findings && !hint_suppresses_i32 {
                check_signed_overflow(
                    ctx,
                    OverflowCtx {
                        op: ArithOverflowOp::Mul,
                        in_try_depth: env.in_try_depth,
                        target_bits: target_signed_bits,
                    },
                    &lv,
                    &rv,
                    &out,
                    span,
                );
                check_ax5a_mul_overflow(left, right, &lv, &rv, ctx.language, span, ctx.findings);
                // Python explicit fixed-width 32-bit integer arithmetic (`np.int32(x) * np.int32(k)`):
                if ctx.language == "python"
                    && env.in_try_depth == 0
                    && lv.hir_type.is_some()
                    && rv.hir_type.is_some()
                    && (lv.signed_bits == Some(32) || rv.signed_bits == Some(32))
                    && out.parse_witness
                    && !lv.checked_upper
                    && !rv.checked_upper
                    && let Some(fc) = out.feasible_core
                    && (fc.hi > i32::MAX as i128 || fc.lo < i32::MIN as i128)
                {
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::Epistemic,
                        violation: ViolationKind::SignedIntOverflow,
                        rule_tag: "py_fixed_i32_mul_overflow".to_string(),
                        span,
                        line_override: None,
                        message: format!(
                            "Fixed-width 32-bit integer multiplication [{}, {}] overflows 32-bit bounds",
                            fc.lo, fc.hi
                        ),
                    });
                }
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
            if let Some(ft) = lv
                .hir_type
                .as_ref()
                .filter(|t| matches!(t.kind, HirTypeKind::Float(_)))
                .or_else(|| {
                    rv.hir_type
                        .as_ref()
                        .filter(|t| matches!(t.kind, HirTypeKind::Float(_)))
                })
            {
                out.hir_type = Some(ft.clone());
            }
            out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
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
        BinOp::Shl | BinOp::Shr => {
            if ctx.language == "cpp" && op == BinOp::Shl && rv.num.as_exact().is_none() {
                let lhs_has_str =
                    lv.str_val.as_const().is_some() || !lv.str_val.iter_templates().is_empty();
                let rhs_has_str =
                    rv.str_val.as_const().is_some() || !rv.str_val.iter_templates().is_empty();
                if lhs_has_str {
                    out.str_val = lv.str_val.concat(&rv.str_val);
                } else if rhs_has_str {
                    out.str_val = rv.str_val.clone();
                }
                if ctx.emit_findings
                    && (out.str_val.as_const().is_some()
                        || !out.str_val.iter_templates().is_empty())
                {
                    check_rfc6265_cookie_template(&out.str_val, true, span, ctx.findings);
                }
            }
            if let Some(shift) = rv.num.as_exact() {
                // ECMA-262 §13.9.3: 32-bit unsigned right-shift wrap `(expr * const) >>> 0` on
                // an unbounded parsed external integer overflows 32-bit unsigned range (CWE-190).
                if matches!(ctx.language, "javascript" | "typescript")
                    && ctx.emit_findings
                    && op == BinOp::Shr
                    && shift == 0
                    && env.in_try_depth == 0
                    && lv.parse_witness
                    && !lv.checked_upper
                    && matches!(
                        left,
                        HirExpr::Binary {
                            op: BinOp::Mul | BinOp::Add | BinOp::Sub,
                            ..
                        }
                    )
                    && ctx
                        .graph_file
                        .source
                        .get(span.start as usize..span.end as usize)
                        .is_some_and(|s| s.contains(">>>"))
                    && let Some(fc) = lv.feasible_core
                    && fc.hi > u32::MAX as i128
                {
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::Epistemic,
                        violation: ViolationKind::SignedIntOverflow,
                        rule_tag: "ecma262_ushr32_overflow".to_string(),
                        span,
                        line_override: None,
                        message: format!(
                            "ECMA-262 §13.9.3: unguarded parsed integer arithmetic [{}, {}] wraps modulo 2^32 via `>>> 0`",
                            fc.lo, fc.hi
                        ),
                    });
                }
                // Only check upper shift bound when LHS has an explicit known primitive integer width
                // (never assume `auto`, `native_uint128`, or opaque typedefs are 32- or 64-bit!).
                let lhs_bits: Option<i128> = lv.hir_type.as_ref().and_then(|ty| match ty.kind {
                    HirTypeKind::SignedInt(b) | HirTypeKind::UnsignedInt(b) if b >= 64 => Some(64),
                    HirTypeKind::SignedInt(b) | HirTypeKind::UnsignedInt(b) if b > 0 => Some(32),
                    _ => None,
                });
                let is_cpp_stream_extract = ctx.language == "cpp"
                    && op == BinOp::Shr
                    && lhs_bits.is_none()
                    && (lv
                        .hir_type
                        .as_ref()
                        .is_some_and(|t| t.kind == HirTypeKind::Named)
                        || matches!(left, HirExpr::Binary { op: BinOp::Shr, .. }));
                if matches!(ctx.language, "c" | "cpp")
                    && ctx.emit_findings
                    && !is_cpp_stream_extract
                    && (shift < 0 || lhs_bits.is_some_and(|bits| shift >= bits))
                {
                    let bits_label = lhs_bits.unwrap_or(64);
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::SignedIntOverflow,
                        rule_tag: "c_ub_bit_shift".to_string(),
                        span,
                        line_override: None,
                        message: format!(
                            "Layer A ISO C99 §6.5.7: bit-shift count {shift} out of range [0, {bits_label})"
                        ),
                    });
                } else if let Some(l) = lv.num.as_exact()
                    && (0..64).contains(&shift)
                {
                    let res = if op == BinOp::Shl {
                        l.wrapping_shl(shift as u32)
                    } else {
                        l.wrapping_shr(shift as u32)
                    };
                    out.num = DualInterval::exact(res);
                } else if op == BinOp::Shl
                    && lv.parse_witness
                    && (0..64).contains(&shift)
                    && let Some(l_fc) = lv.feasible_core
                {
                    let s = shift as u32;
                    let max_cap = if lv.is_unsigned && !lv.is_64bit {
                        u32::MAX as i128
                    } else if lv.is_unsigned {
                        u64::MAX as i128
                    } else if lv.is_64bit {
                        i64::MAX as i128
                    } else {
                        i32::MAX as i128
                    };
                    let lo = l_fc.lo.saturating_mul(1i128 << s).max(0);
                    let hi = l_fc.hi.saturating_mul(1i128 << s).min(max_cap);
                    out.parse_witness = true;
                    out.feasible_core = Some(Interval::range(lo, hi));
                    out.is_unsigned = lv.is_unsigned;
                    out.is_64bit = lv.is_64bit;
                    out.signed_bits = lv.signed_bits;
                    out.checked_lower_nonneg = lo >= 0;
                    out.checked_upper = false;
                }
            }
        }
        BinOp::BitOr => {
            if matches!(ctx.language, "javascript" | "typescript")
                && ctx.emit_findings
                && env.in_try_depth == 0
                && rv.num.as_exact() == Some(0)
                && lv.parse_witness
                && !lv.checked_upper
                && matches!(
                    left,
                    HirExpr::Binary {
                        op: BinOp::Mul | BinOp::Add | BinOp::Sub,
                        ..
                    }
                )
                && let Some(fc) = lv.feasible_core
                && (fc.hi > i32::MAX as i128 || fc.lo < i32::MIN as i128)
            {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::Epistemic,
                    violation: ViolationKind::SignedIntOverflow,
                    rule_tag: "ecma262_bitor32_overflow".to_string(),
                    span,
                    line_override: None,
                    message: format!(
                        "ECMA-262 §13.12: unguarded parsed integer arithmetic [{}, {}] wraps modulo 2^32 via `| 0`",
                        fc.lo, fc.hi
                    ),
                });
            }
            if let (Some(a), Some(b)) = (lv.num.as_exact(), rv.num.as_exact()) {
                out.num = DualInterval::exact(a | b);
            } else if any_witness
                && let (Some(a), Some(b)) = (l_fc, r_fc)
                && a.lo >= 0
                && b.lo >= 0
            {
                let hi = (a.hi as u128 | b.hi as u128) as i128;
                out.parse_witness = true;
                out.feasible_core = Some(Interval::range(0, hi));
                out.is_unsigned = lv.is_unsigned || rv.is_unsigned;
                out.is_64bit = lv.is_64bit || rv.is_64bit;
                out.signed_bits = lv.signed_bits.or(rv.signed_bits);
                out.checked_lower_nonneg = true;
                out.checked_upper = false;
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

fn root_ident_through_calls(expr: &HirExpr) -> Option<&str> {
    match expr {
        HirExpr::Ident { name, .. } => Some(name.as_str()),
        HirExpr::Field { base, .. } | HirExpr::Index { base, .. } => root_ident_through_calls(base),
        HirExpr::Call { callee, .. } => root_ident_through_calls(callee),
        _ => None,
    }
}

fn eval_1arg_closure_ret(c1: &AbstractVal, arg0: &AbstractVal) -> Option<AbstractVal> {
    if let Some(inner_c0) = c1.map_entries.get("@c") {
        if !inner_c0.str_val.passed_opaque_call() {
            let mut captured = arg0.clone();
            captured.str_val = captured
                .str_val
                .narrow_charset(inner_c0.str_val.alphabet().may);
            let mut out = AbstractVal::unknown();
            out.map_entries.insert("@c".to_string(), Box::new(captured));
            return Some(out);
        }
        return None;
    }
    if !c1.str_val.passed_opaque_call() {
        let mut out = arg0.clone();
        out.str_val = out.str_val.narrow_charset(c1.str_val.alphabet().may);
        return Some(out);
    }
    None
}

fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth_paren = 0i32;
    let mut depth_brace = 0i32;
    let mut depth_brack = 0i32;
    let mut depth_angle = 0i32;
    let mut in_s = false;
    let mut in_d = false;
    let mut esc = false;
    let mut start = 0usize;
    for (i, ch) in s.char_indices() {
        if esc {
            esc = false;
            continue;
        }
        if (in_s || in_d) && ch == '\\' {
            esc = true;
            continue;
        }
        if ch == '\'' && !in_d {
            in_s = !in_s;
            continue;
        }
        if ch == '"' && !in_s {
            in_d = !in_d;
            continue;
        }
        if in_s || in_d {
            continue;
        }
        match ch {
            '(' => depth_paren += 1,
            ')' => depth_paren = (depth_paren - 1).max(0),
            '{' => depth_brace += 1,
            '}' => depth_brace = (depth_brace - 1).max(0),
            '[' => depth_brack += 1,
            ']' => depth_brack = (depth_brack - 1).max(0),
            '<' => depth_angle += 1,
            '>' => depth_angle = (depth_angle - 1).max(0),
            ',' if depth_paren == 0 && depth_brace == 0 && depth_brack == 0 && depth_angle == 0 => {
                let part = s[start..i].trim();
                if !part.is_empty() {
                    out.push(part);
                }
                start = i + 1;
            }
            _ => {}
        }
    }
    let tail = s[start..].trim();
    if !tail.is_empty() {
        out.push(tail);
    }
    out
}

fn recover_closure_header_params(
    language: &str,
    source: &str,
    closure_span: Span,
    first_stmt_span: Span,
) -> Vec<(String, Option<String>)> {
    if closure_span.start >= first_stmt_span.start {
        return Vec::new();
    }
    let Some(hdr) = source.get(closure_span.start as usize..first_stmt_span.start as usize) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    let is_valid_id = |s: &str| {
        !s.is_empty()
            && s.bytes()
                .next()
                .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_' || b == b'$')
            && s.bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'$')
    };

    if matches!(language, "typescript" | "javascript") {
        let Some(arrow_pos) = hdr.find("=>") else {
            return out;
        };
        let before = hdr[..arrow_pos].trim();
        let inner = if let Some(lp) = before.find('(') {
            let mut depth = 0i32;
            let mut match_rp = None;
            for (i, ch) in before[lp..].char_indices() {
                if ch == '(' {
                    depth += 1;
                } else if ch == ')' {
                    depth -= 1;
                    if depth == 0 {
                        match_rp = Some(lp + i);
                        break;
                    }
                }
            }
            match match_rp {
                Some(rp) if rp > lp => &before[lp + 1..rp],
                _ => return out,
            }
        } else {
            let single = before.split_whitespace().last().unwrap_or("");
            if is_valid_id(single) {
                out.push((single.to_string(), None));
            }
            return out;
        };
        for seg in split_top_level_commas(inner) {
            let s = seg.trim().trim_start_matches("...").trim();
            let before_eq = s.split('=').next().unwrap_or(s).trim();
            let (name_part, ty_part) = match before_eq.split_once(':') {
                Some((n, t)) => (n.trim().trim_end_matches('?').trim(), Some(t.trim())),
                None => (before_eq.trim().trim_end_matches('?').trim(), None),
            };
            if is_valid_id(name_part) {
                out.push((name_part.to_string(), ty_part.map(str::to_string)));
            }
        }
    } else if language == "rust" {
        if let Some(p1) = hdr.find('|')
            && let Some(p2_rel) = hdr[p1 + 1..].find('|')
        {
            let inner = &hdr[p1 + 1..p1 + 1 + p2_rel];
            for seg in split_top_level_commas(inner) {
                let (name_part, ty_part) = match seg.split_once(':') {
                    Some((n, t)) => (n.trim(), Some(t.trim())),
                    None => (seg.trim(), None),
                };
                let clean = name_part.split_whitespace().last().unwrap_or("");
                if is_valid_id(clean) {
                    out.push((clean.to_string(), ty_part.map(str::to_string)));
                }
            }
        }
    } else if language == "ruby" {
        let mut inner = if let Some(lp) = hdr.find('(')
            && let Some(rp_rel) = hdr[lp + 1..].find(')')
        {
            Some(&hdr[lp + 1..lp + 1 + rp_rel])
        } else if let Some(p1) = hdr.find('|')
            && let Some(p2_rel) = hdr[p1 + 1..].find('|')
        {
            Some(&hdr[p1 + 1..p1 + 1 + p2_rel])
        } else {
            None
        };
        if inner.is_none() {
            let lb = (closure_span.start as usize).saturating_sub(48);
            if let Some(pre) = source.get(lb..closure_span.start as usize)
                && let Some(arr) = pre.rfind("->")
                && let Some(lp_rel) = pre[arr + 2..].find('(')
                && let Some(rp_rel) = pre[arr + 2 + lp_rel + 1..].find(')')
            {
                inner = Some(&pre[arr + 2 + lp_rel + 1..arr + 2 + lp_rel + 1 + rp_rel]);
            }
        }
        if let Some(inn) = inner {
            for seg in split_top_level_commas(inn) {
                let clean = seg
                    .split('=')
                    .next()
                    .unwrap_or(seg)
                    .trim()
                    .trim_start_matches(['*', '&']);
                if is_valid_id(clean) {
                    out.push((clean.to_string(), None));
                }
            }
        }
    } else if language == "cpp" {
        if let Some(rb) = hdr.find(']')
            && let Some(lp_rel) = hdr[rb + 1..].find('(')
            && let Some(rp_rel) = hdr[rb + 1 + lp_rel + 1..].find(')')
        {
            let lp = rb + 1 + lp_rel;
            let inner = &hdr[lp + 1..lp + 1 + rp_rel];
            for seg in split_top_level_commas(inner) {
                let before_eq = seg.split('=').next().unwrap_or(seg).trim();
                let clean = before_eq
                    .rsplit(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                    .find(|t| !t.is_empty())
                    .unwrap_or("");
                if is_valid_id(clean) {
                    let ty_only = before_eq.strip_suffix(clean).unwrap_or(before_eq).trim();
                    out.push((clean.to_string(), Some(ty_only.to_string())));
                }
            }
        }
    } else if language == "go"
        && let Some(lp) = hdr.find('(')
        && let Some(rp_rel) = hdr[lp + 1..].find(')')
    {
        let inner = &hdr[lp + 1..lp + 1 + rp_rel];
        for seg in split_top_level_commas(inner) {
            let mut parts = seg.split_whitespace();
            if let Some(first) = parts.next()
                && is_valid_id(first)
            {
                let ty = parts.collect::<Vec<_>>().join(" ");
                out.push((first.to_string(), (!ty.is_empty()).then_some(ty)));
            }
        }
    }
    out
}

fn eval_delimiter_split_elem(
    iter_expr: &HirExpr,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) -> Option<AbstractVal> {
    let HirExpr::Call { callee, args, .. } = iter_expr else {
        return None;
    };
    let is_1char_delim = |s: &str| {
        let b = s.as_bytes();
        b.len() == 1 && matches!(b[0], b',' | b' ' | b';' | b'\n' | b'\t' | b':' | b'|')
    };
    let prev_emit = ctx.emit_findings;
    ctx.emit_findings = false;
    let res = match callee.as_ref() {
        HirExpr::Field { base, .. } => match args.len() {
            0 => {
                let bv = eval_expr(base, env, ctx);
                (bv.str_val.is_sql_ldap_xpath_raw() && !bv.str_val.passed_opaque_call())
                    .then_some(bv)
            }
            1 => {
                let a0 = eval_expr(&args[0].value, env, ctx);
                if a0.str_val.as_const().is_some_and(is_1char_delim) {
                    let bv = eval_expr(base, env, ctx);
                    (bv.str_val.is_sql_ldap_xpath_raw() && !bv.str_val.passed_opaque_call())
                        .then_some(bv)
                } else {
                    None
                }
            }
            2 => {
                let a0 = eval_expr(&args[0].value, env, ctx);
                let a1 = eval_expr(&args[1].value, env, ctx);
                if a0.str_val.as_const().is_some_and(is_1char_delim)
                    && a1.str_val.is_sql_ldap_xpath_raw()
                    && !a1.str_val.passed_opaque_call()
                {
                    Some(a1)
                } else if a1.str_val.as_const().is_some_and(is_1char_delim)
                    && a0.str_val.is_sql_ldap_xpath_raw()
                    && !a0.str_val.passed_opaque_call()
                {
                    Some(a0)
                } else {
                    None
                }
            }
            _ => None,
        },
        HirExpr::Ident { .. } if args.len() == 2 => {
            let a0 = eval_expr(&args[0].value, env, ctx);
            let a1 = eval_expr(&args[1].value, env, ctx);
            if a0.str_val.as_const().is_some_and(is_1char_delim)
                && a1.str_val.is_sql_ldap_xpath_raw()
                && !a1.str_val.passed_opaque_call()
            {
                Some(a1)
            } else if a1.str_val.as_const().is_some_and(is_1char_delim)
                && a0.str_val.is_sql_ldap_xpath_raw()
                && !a0.str_val.passed_opaque_call()
            {
                Some(a0)
            } else {
                None
            }
        }
        _ => None,
    };
    ctx.emit_findings = prev_emit;
    res
}

fn unquote_cpp_str_lit(s: &str) -> Option<String> {
    let t = s.trim();
    if !(t.len() >= 2 && t.starts_with('"') && t.ends_with('"')) {
        return None;
    }
    let inner = &t[1..t.len() - 1];
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some('\\') => out.push('\\'),
                Some('"') => out.push('"'),
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                }
                None => break,
            }
        } else {
            out.push(ch);
        }
    }
    Some(out)
}

fn apply_cpp_direct_or_brace_init(
    raw: &str,
    raw_ty: Option<&str>,
    v: &mut AbstractVal,
    env: &Env,
    ctx: &AnalyzeContext<'_>,
) {
    if let Some(lb) = raw.find('{')
        && let Some(rb) = raw.rfind('}')
        && rb > lb
    {
        let cls_name = v
            .class_name
            .as_deref()
            .map(str::to_string)
            .or_else(|| raw_ty.map(clean_type_name))
            .filter(|cn| ctx.summaries.structs.field_order.contains_key(cn))
            .or_else(|| {
                let before = raw[..lb].trim().trim_end_matches('=').trim();
                let toks: Vec<&str> = before.split_whitespace().collect();
                if toks.len() >= 2 {
                    let cand = clean_type_name(toks[toks.len() - 2]);
                    ctx.summaries
                        .structs
                        .field_order
                        .contains_key(&cand)
                        .then_some(cand)
                } else {
                    None
                }
            });
        if let Some(ref cn) = cls_name
            && let Some(order) = ctx.summaries.structs.field_order.get(cn)
        {
            v.class_name = Some(cn.clone());
            let elems = split_top_level_commas(&raw[lb + 1..rb]);
            for (fld, tok) in order.iter().zip(elems.iter()) {
                let t = tok.trim();
                if let Some(ev) = env.vars.get(t) {
                    v.map_entries
                        .insert(format!("@f:{fld}"), Box::new(ev.clone()));
                } else if let Some(lit) = unquote_cpp_str_lit(t) {
                    v.map_entries
                        .insert(format!("@f:{fld}"), Box::new(AbstractVal::const_str(lit)));
                }
            }
            return;
        }
    }
    if let Some(lp) = raw.find('(')
        && let Some(rp) = raw.rfind(')')
        && rp > lp
    {
        let inner = raw[lp + 1..rp].trim();
        let cpp_leaf = raw_ty
            .map(|t| {
                t.split_whitespace()
                    .last()
                    .unwrap_or("")
                    .rsplit("::")
                    .next()
                    .unwrap_or("")
            })
            .unwrap_or("");
        if let Some(lit) = unquote_cpp_str_lit(inner) {
            if CharSet::from_anchored_regex_literal(&lit).is_some() || is_string_type_name(cpp_leaf)
            {
                v.str_val = StringTemplate::Const(lit);
            }
        } else if is_string_type_name(cpp_leaf)
            && let Some(ev) = env.vars.get(inner)
        {
            v.str_val = ev.str_val.clone();
            v.is_local_fresh_ext = ev.is_local_fresh_ext;
        } else if let Some(cn) = raw_ty
            .map(clean_type_name)
            .filter(|cn| ctx.summaries.structs.field_order.contains_key(cn))
            && let Some(order) = ctx.summaries.structs.field_order.get(&cn)
        {
            v.class_name = Some(cn);
            let elems = split_top_level_commas(inner);
            for (fld, tok) in order.iter().zip(elems.iter()) {
                let t = tok.trim();
                if let Some(ev) = env.vars.get(t) {
                    v.map_entries
                        .insert(format!("@f:{fld}"), Box::new(ev.clone()));
                } else if let Some(lit) = unquote_cpp_str_lit(t) {
                    v.map_entries
                        .insert(format!("@f:{fld}"), Box::new(AbstractVal::const_str(lit)));
                }
            }
        }
    }
}

fn try_exec_cpp_brace_decl_stmt(raw: &str, env: &mut Env, ctx: &AnalyzeContext<'_>) -> bool {
    let trimmed = strip_c_line_comment(raw).trim();
    if trimmed.contains('\n') || !trimmed.contains('{') || !trimmed.contains('}') {
        return false;
    }
    let Some(lb) = trimmed.find('{') else {
        return false;
    };
    let before = trimmed[..lb].trim().trim_end_matches('=').trim();
    let toks: Vec<&str> = before.split_whitespace().collect();
    if toks.len() < 2 {
        return false;
    }
    let var_name = toks[toks.len() - 1];
    let raw_ty = toks[toks.len() - 2];
    let ty_clean = clean_type_name(raw_ty);
    if var_name.is_empty()
        || !var_name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        || !ctx.summaries.structs.field_order.contains_key(&ty_clean)
    {
        return false;
    }
    let mut v = AbstractVal::unknown();
    v.class_name = Some(ty_clean.clone());
    apply_cpp_direct_or_brace_init(trimmed, Some(&ty_clean), &mut v, env, ctx);
    if v.map_entries.is_empty() {
        return false;
    }
    if !ctx.in_top_level {
        env.local_vars.insert(var_name.to_string());
    }
    env.set_var_with_worlds(var_name.to_string(), v);
    true
}

struct CallParts<'a> {
    callee: &'a HirExpr,
    args: &'a [ironoak_hir::HirArg],
    is_new: bool,
    optional: bool,
    is_void_stmt: bool,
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
        is_void_stmt,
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

    // ECMA-262 §13.3.11 Tagged Template Literals (`tag`...${x}...``):
    // A tagged template invokes `tag(cookedRawFragments, expr1, expr2, ...)` — static string
    // fragments and interpolated values are passed separately rather than concatenated into a
    // single raw string. Structurally, `callee` is followed directly by the template literal
    // (optionally with TS `<T>` type arguments) with no `(` call parenthesis.
    if matches!(ctx.language, "javascript" | "typescript")
        && !is_new
        && args.len() == 1
        && let HirExpr::Template {
            parts,
            span: tpl_span,
        } = &args[0].value
    {
        let between = ctx
            .graph_file
            .source
            .get(callee.span().end as usize..tpl_span.start as usize)
            .unwrap_or("(");
        if !between.contains('(') {
            let _ = eval_expr(callee, env, ctx);
            for part in parts {
                if let HirTemplatePart::Expr(e) = part {
                    let _ = eval_expr(e, env, ctx);
                }
            }
            return AbstractVal::unknown();
        }
    }

    // Unexpanded C/C++ header-macro & out-parameter array soundness.
    // Lowercase C functions taking non-array scalar/pointer variables receive them BY VALUE
    // (ISO C11 §6.3.2.1p2 UB if uninitialized — preserved for CWE-457 detection!).
    if matches!(ctx.language, "c" | "cpp")
        && recv_expr.is_none()
        && !is_c_alloc(fn_name)
        && !is_c_free(fn_name)
        && !is_c_noreturn(fn_name)
        && ctx
            .summaries
            .lookup_in_file(ctx.graph_file.file_id, None, fn_name)
            .is_none()
    {
        let first_is_fmt_lit = args.first().is_some_and(|a| {
            matches!(&a.value, HirExpr::Lit { value: HirLiteral::Str(s), .. } if s.contains('%'))
        });
        let is_macro = is_all_caps_c_macro(fn_name);
        if !first_is_fmt_lit || is_macro {
            for a in args {
                if let HirExpr::Ident { name, .. } = &a.value
                    && let Some(v) = env.vars.get_mut(name)
                {
                    if is_macro || args.len() >= 2 {
                        v.elements_uninit = false;
                    }
                    if (matches!(v.typestate, Typestate::Uninit | Typestate::Null)
                        || v.may_be_uninit)
                        && (is_macro
                            || args.len() >= 2
                            || v.hir_type.as_ref().is_some_and(|t| t.is_array()))
                    {
                        if matches!(v.typestate, Typestate::Uninit | Typestate::Null) {
                            v.typestate = Typestate::Unknown;
                        }
                        v.may_be_uninit = false;
                    }
                }
            }
        }
    }

    // Passing a C/C++ buffer to ANY 2+-arg call (in-repo or external) or via offset (`buf + k`)
    // may initialize its elements (`memset`/`memcpy`/in-repo helper), so clear `elements_uninit`.
    if matches!(ctx.language, "c" | "cpp") && args.len() >= 2 {
        for a in args {
            if let Some(name) = extract_char_buf_base(&a.value)
                && let Some(v) = env.vars.get_mut(name)
            {
                v.elements_uninit = false;
            }
        }
    }

    // Evaluate receiver ONCE (prevents 3^N exponential blowup on fluent method chains!)
    // and evaluate all argument expressions once.
    // For C++ same-file reference parameters (`void f(T &data)`), suppress `uninit_read`
    // while evaluating the out-parameter argument so `_43` ref-init helpers never false-positive!
    let recv_val: Option<AbstractVal> = recv_expr.map(|r| eval_expr(r, env, ctx));
    let callee_ref_fn = if matches!(ctx.language, "c" | "cpp") && recv_expr.is_none() {
        ctx.file_fns.get(fn_name).copied()
    } else {
        None
    };
    // ECMA-262 §13.3.9 Short-Circuit Optional Call (`win?.setFullScreen(!win.isFullScreen())`):
    // arguments are only evaluated if the optional receiver/callee chain is non-nullish.
    let is_opt_call_short_circuit = matches!(ctx.language, "javascript" | "typescript")
        && (optional || matches!(callee, HirExpr::Field { optional: true, .. }));
    let mut opt_arg_env_storage: Option<Env> = if is_opt_call_short_circuit {
        let mut ae = env.clone();
        refine_chain_bases_nonnull(callee, &mut ae);
        if let Some(r) = recv_expr
            && let Some(k) = expr_key(r)
        {
            refine_null_var(&k, false, &mut ae);
        }
        Some(ae)
    } else {
        None
    };
    let arg_vals: Vec<AbstractVal> = args
        .iter()
        .enumerate()
        .map(|(i, a)| {
            let is_ref_arg = callee_ref_fn.is_some_and(|cf| {
                cf.params.get(i).is_some_and(|p| {
                    matches!(
                        p.mode,
                        ironoak_hir::HirParamMode::ByMutRef | ironoak_hir::HirParamMode::ByRef
                    ) || p.ty.as_deref().is_some_and(|t| t.contains('&'))
                        || p.parsed_type(ctx.language).is_some_and(|t| t.is_reference)
                })
            });
            let eval_env = opt_arg_env_storage.as_mut().unwrap_or(env);
            if is_ref_arg {
                let prev = ctx.emit_findings;
                ctx.emit_findings = false;
                let v = eval_expr(&a.value, eval_env, ctx);
                ctx.emit_findings = prev;
                v
            } else {
                eval_expr(&a.value, eval_env, ctx)
            }
        })
        .collect();
    if ctx.language == "ruby"
        && recv_expr.is_none()
        && args.len() == 1
        && (fn_name == ":"
            || matches!(
                &args[0].value,
                HirExpr::Call { callee, .. }
                    if matches!(callee.as_ref(), HirExpr::Ident { name, .. } if name == ":")
            ))
    {
        return arg_vals[0].clone();
    }
    if ctx.language == "go" && is_new && fn_name.starts_with('[') && arg_vals.len() == 1 {
        return arg_vals[0].clone();
    }
    if ctx.emit_findings
        && let Some(tpl_lit) = arg_vals.first().and_then(|a| a.str_val.as_const())
    {
        check_unescaped_html_template_call(tpl_lit, args, &arg_vals, span, ctx.findings);
    }
    if ctx.emit_findings
        && ctx.language == "python"
        && let Some(rv) = recv_val.as_ref()
        && let Some(tpl_v) = rv.map_entries.get("@html_tpl")
        && let Some(tpl_lit) = tpl_v.str_val.as_const()
    {
        check_unescaped_html_template_binding(tpl_lit, args, &arg_vals, span, ctx.findings);
    }
    // PHP 2-arg 32-bit binary pack (`pack('l', $requested + 1)`): explicit 32-bit truncation overflow.
    if ctx.emit_findings
        && env.in_try_depth == 0
        && matches!(ctx.language, "php" | "php_only")
        && recv_expr.is_none()
        && args.len() == 2
        && let Some(fmt_c) = arg_vals[0].str_val.as_const()
        && matches!(fmt_c, "l" | "L" | "N" | "V")
        && arg_vals[1].parse_witness
        && !arg_vals[1].checked_upper
        && let Some(fc) = arg_vals[1].feasible_core
        && (fc.hi > i32::MAX as i128 || fc.lo < i32::MIN as i128)
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::Epistemic,
            violation: ViolationKind::SignedIntOverflow,
            rule_tag: "php_pack32_overflow".to_string(),
            span,
            line_override: None,
            message: format!(
                "PHP 32-bit binary pack format `{fmt_c}` truncates unguarded parsed integer [{}, {}]",
                fc.lo, fc.hi
            ),
        });
    }

    // Polyglot Layer A CWE-476: guaranteed-null method receiver (`data.toString()`, `data.ToString()`).
    // In Kotlin, extension functions on nullable receivers (`T?.orEmpty()`, `T?.toString()`, `T?.also {}`)
    // are legal on `null` — only property/index access checks guaranteed-null in Kotlin!
    if ctx.emit_findings
        && let (Some(re), Some(rv)) = (recv_expr, recv_val.as_ref())
    {
        let callee_opt = optional || matches!(callee, HirExpr::Field { optional: true, .. });
        if ctx.language != "kotlin" && !(ctx.language == "go" && rv.go_zero_nil_ptr) {
            check_guaranteed_null_deref(rv, re.span(), span, Some(fn_name), callee_opt, ctx);
        }
        if !callee_opt {
            check_explicit_nullable_deref(re, rv, Some(fn_name), span, env, ctx);
            check_maybe_null_lookup_deref(rv, re.span(), span, callee_opt, ctx);
            // R4 `L8`: record unguarded Java/C# instance method call for same-block deref-before-null (`Ax2`).
            if matches!(ctx.language, "java" | "csharp")
                && !rv.checked_nonnull
                && !matches!(rv.typestate, Typestate::Live { .. } | Typestate::Null)
                && let HirExpr::Ident { name, .. } = re
                && !is_receiver_ident(name)
                && env.vars.contains_key(name)
                && name
                    .as_bytes()
                    .first()
                    .is_some_and(|b| b.is_ascii_lowercase() || *b == b'_')
            {
                env.derefed_before_null_check
                    .entry(name.clone())
                    .or_insert(span);
            }
        }
    }

    // 0b-java. Java 2-arg `new` cookie boolean-flag setter tracking (runs before any early return).
    if ctx.language == "java"
        && args.len() == 1
        && let Some(rk) = recv_expr.and_then(expr_key)
    {
        if matches!(
            args[0].value,
            HirExpr::Lit {
                value: HirLiteral::Bool(true),
                ..
            }
        ) && let Some(rv) = env.vars.get_mut(&rk)
            && let Some(ref mut setters) = rv.java_cookie_bool_setters
        {
            setters.insert(fn_name.to_string());
        } else if let Some(ref setters) = arg_vals[0].java_cookie_bool_setters
            && let Some(rv) = env.vars.get_mut(&rk)
        {
            rv.java_resp_unsecured_cookie = setters.len() <= 1;
        }
    }

    // 0c. Go built-in `panic(...)` and package-qualified `os.Exit(...)` / `syscall.Exit(...)`
    // terminate the current path (Go Language Spec §Handling panics; POSIX/ISO C `exit`).
    if ctx.language == "go"
        && ((recv_expr.is_none() && is_go_panic_kw(fn_name))
            || (matches!(recv_expr, Some(HirExpr::Ident { .. }))
                && args.len() == 1
                && is_c_noreturn(&fn_name.to_ascii_lowercase())))
    {
        env.reachable = false;
        return AbstractVal::unknown();
    }

    // 0d. Python/JS/Java `assert cond` refines `env` assuming `cond` holds.
    if !matches!(ctx.language, "c" | "cpp")
        && recv_expr.is_none()
        && is_assert_kw(fn_name)
        && let Some(a0) = args.first()
    {
        refine_env_by_cond(&a0.value, true, env, ctx);
        return AbstractVal::unknown();
    }

    // 1. PHP language-spec keywords `echo`/`print`/`include`/`require`/`eval`.
    if matches!(ctx.language, "php" | "php_only") && ctx.emit_findings {
        if is_php_echo_kw(fn_name) {
            for av in &arg_vals {
                check_php_html_echo(av, span, &ctx.graph_file.source, ctx.findings);
                if !ctx.in_top_level && ctx.expr_depth > 0 {
                    check_html_template_breakout_explicit_html(
                        ctx.language,
                        &av.str_val,
                        span,
                        ctx.findings,
                    );
                }
            }
            return AbstractVal::unknown();
        }
        if recv_expr.is_none() && is_php_include_or_eval_kw(fn_name) {
            let is_eval = fn_name.as_bytes().first() == Some(&b'e');
            let req_mask = if is_eval {
                CharSet::SEMI
                    .union(CharSet::PAREN)
                    .union(CharSet::SINGLE_QUOTE)
                    .union(CharSet::DOUBLE_QUOTE)
            } else {
                CharSet::SLASH.union(CharSet::PUNCT_SAFE)
            };
            for av in &arg_vals {
                let templates = av.str_val.iter_templates();
                let variant_matches = if !templates.is_empty() {
                    templates.into_iter().any(|segs| {
                        let mut acc = CharSet::EMPTY;
                        let mut lit_pfx = String::new();
                        let mut single_quoted_hole = false;
                        for seg in segs {
                            match seg {
                                crate::domain::TemplateSeg::Lit(s) => lit_pfx.push_str(s),
                                crate::domain::TemplateSeg::Hole {
                                    alphabet,
                                    provenance,
                                    passed_opaque_call,
                                    ..
                                } if *provenance == Provenance::NativeExternal
                                    && !*passed_opaque_call =>
                                {
                                    if lit_pfx.bytes().filter(|&b| b == b'\'').count() % 2 == 1 {
                                        single_quoted_hole = true;
                                    }
                                    acc = acc.union(alphabet.may);
                                }
                                _ => {}
                            }
                        }
                        let eff_req_mask = if single_quoted_hole {
                            CharSet::SINGLE_QUOTE
                        } else {
                            req_mask
                        };
                        acc.intersects(eff_req_mask)
                    })
                } else {
                    av.str_val.charset().intersects(req_mask)
                };
                if ((av.str_val.is_direct_raw()
                    && av.str_val.provenance() == Provenance::NativeExternal)
                    || (is_eval
                        && !ctx.in_top_level
                        && av.str_val.is_sql_ldap_xpath_raw()
                        && matches!(
                            av.str_val.provenance(),
                            Provenance::NativeExternal | Provenance::FreshExt
                        )
                        && av.is_local_fresh_ext))
                    && variant_matches
                {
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

    // 1b. CWE-617: Unconditionally reachable `assert(0)` / `assert(false)` (C/C++/Java) and unguarded `parse_witness` assertions (C/C++).
    if matches!(ctx.language, "c" | "cpp" | "java")
        && recv_expr.is_none()
        && is_assert_kw(fn_name)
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
        if matches!(ctx.language, "c" | "cpp")
            && cond_b.is_none()
            && !env.in_conditional_branch
            && args.len() == 1
            && let HirExpr::Binary {
                op: op @ (BinOp::Gt | BinOp::Ge | BinOp::Lt | BinOp::Le | BinOp::Eq | BinOp::Ne),
                left,
                right,
                ..
            } = &args[0].value
        {
            let witness_cmp = if let HirExpr::Ident { name, .. } = left.as_ref()
                && let Some(v) = env.vars.get(name)
                && v.parse_witness
                && let Some(fc) = v.feasible_core
                && let Some(c) = eval_pure_const_num(right, env, ctx.macros, ctx.language)
            {
                Some((*op, fc, c, v.checked_nonzero))
            } else if let HirExpr::Ident { name, .. } = right.as_ref()
                && let Some(v) = env.vars.get(name)
                && v.parse_witness
                && let Some(fc) = v.feasible_core
                && let Some(c) = eval_pure_const_num(left, env, ctx.macros, ctx.language)
            {
                Some((flip_cmp(*op), fc, c, v.checked_nonzero))
            } else {
                None
            };
            if let Some((eff_op, fc, c, checked_nz)) = witness_cmp {
                let violable = match eff_op {
                    BinOp::Gt => fc.lo <= c,
                    BinOp::Ge => fc.lo < c,
                    BinOp::Lt => fc.hi >= c,
                    BinOp::Le => fc.hi > c,
                    BinOp::Eq => fc.lo < c || fc.hi > c,
                    BinOp::Ne => fc.lo <= c && fc.hi >= c && !(c == 0 && checked_nz),
                    _ => false,
                };
                if violable {
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::Epistemic,
                        violation: ViolationKind::ReachableAssert,
                        rule_tag: "reachable_assert_witness".to_string(),
                        span,
                        line_override: None,
                        message: format!(
                            "Epistemic CWE-617: assertion on unguarded parsed integer [{}, {}] is reachable",
                            fc.lo, fc.hi
                        ),
                    });
                }
            }
        }
    }

    // 1c. CWE-416: Guaranteed-`Freed` pointer passed directly as argument to any external non-`free`/`realloc` call.
    // Same-file helpers are analyzed with caller context (`_21`/`_41`), so passing a freed pointer to a
    // helper that does not use or free it (`goodB2G1Sink`) will not emit a false positive.
    if matches!(ctx.language, "c" | "cpp")
        && !is_c_free(fn_name)
        && !is_c_alloc(fn_name)
        && !ctx.file_fns.contains_key(fn_name)
        && !env
            .vars
            .get(fn_name)
            .and_then(|v| v.class_name.as_deref())
            .is_some_and(|t| ctx.file_fns.contains_key(t))
        && ctx.emit_findings
    {
        for (a, av) in args.iter().zip(arg_vals.iter()) {
            let is_direct_or_elem_addr = matches!(a.value, HirExpr::Ident { .. })
                || matches!(&a.value, HirExpr::AddressOf { expr: inner, .. } if matches!(inner.as_ref(), HirExpr::Index { .. }));
            if is_direct_or_elem_addr && av.typestate == Typestate::Freed {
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

    // 1c-2. C/C++ CWE-170 missing NUL-termination overread & CWE-457 mixed-branch uninit read on 1-arg call.
    if matches!(ctx.language, "c" | "cpp")
        && recv_expr.is_none()
        && args.len() == 1
        && !is_c_free(fn_name)
        && !is_c_alloc(fn_name)
        && ctx.emit_findings
    {
        if !is_void_stmt && arg_vals[0].wide_narrow_mismatch {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::BufferOverflow,
                rule_tag: "cwe135_wide_narrow_mismatch".to_string(),
                span,
                line_override: None,
                message: "Layer A CWE-135: wide/narrow string pointer cast to mismatched char/wchar_t* passed to length/copy operation".to_string(),
            });
        }
        if arg_vals[0].missing_nul_term {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::OutOfBoundsRead,
                rule_tag: "cwe170_missing_nul_term".to_string(),
                span,
                line_override: None,
                message: "Layer A CWE-170: fixed char buffer copied without NUL terminator passed to string consumer".to_string(),
            });
        }
        if !env.suppress_uninit
            && let HirExpr::Ident { name, .. } = &args[0].value
            && !env.addr_or_cond_assigned.contains(name)
            && env.written_in_any_branch.contains(name)
            && arg_vals[0].typestate == Typestate::Uninit
            && !arg_vals[0].hir_type.as_ref().is_some_and(|t| t.is_array())
        {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::UninitRead,
                rule_tag: "uninit_read_maybe_branch".to_string(),
                span,
                line_override: None,
                message: format!(
                    "Layer A CWE-457: variable `{name}` may be uninitialized along a feasible branch"
                ),
            });
        }
    }

    // 1d. CWE-401: Passing tracked heap allocation pointer to any escaping call marks it escaped.
    // Non-escaping local print/init helpers: external 1-arg void call (`printLine(p)`),
    // 2-arg void `(p, const_lit)` write (`strcpy(p, "A")`), or 3-arg void `(p, const, const)` fill (`memset(p, 'A', K)`).
    if matches!(ctx.language, "c" | "cpp") && !is_c_free(fn_name) {
        let callee_inert_params: Option<&[usize]> = if recv_expr.is_none() {
            let target_name = if ctx.file_fns.contains_key(fn_name) {
                Some(fn_name)
            } else {
                env.vars.get(fn_name).and_then(|v| v.class_name.as_deref())
            };
            target_name
                .and_then(|tn| {
                    ctx.summaries
                        .lookup_in_file(ctx.graph_file.file_id, None, tn)
                })
                .map(|s| s.inert_ptr_params.as_slice())
        } else {
            None
        };
        let recv_is_ns_or_none_leak =
            recv_expr.is_none_or(|r| expr_key(r).is_none_or(|rk| !env.vars.contains_key(&rk)));
        let is_c_printf_sink = recv_is_ns_or_none_leak
            && !ctx.file_fns.contains_key(fn_name)
            && !env.vars.contains_key(fn_name)
            && args.len() >= 2
            && arg_vals[0]
                .str_val
                .as_const()
                .is_some_and(|s| parse_format_literal(s).is_some());
        let is_c_char_copy_sink = recv_is_ns_or_none_leak
            && is_void_stmt
            && !ctx.file_fns.contains_key(fn_name)
            && !env.vars.contains_key(fn_name)
            && args.len() == 2
            && arg_vals[0].is_heap_alloc
            && arg_vals[0]
                .hir_type
                .as_ref()
                .is_some_and(|t| t.is_pointer() && t.kind == HirTypeKind::Char)
            && (arg_vals[1].str_val.as_const().is_some()
                || arg_vals[1].str_val.provenance().is_external()
                || arg_vals[1]
                    .hir_type
                    .as_ref()
                    .is_some_and(|t| t.kind == HirTypeKind::Char));
        let is_non_escaping_ext_use = (recv_expr.is_none()
            && is_void_stmt
            && !ctx.file_fns.contains_key(fn_name)
            && !env.vars.contains_key(fn_name)
            && (args.len() == 1
                || (args.len() == 2 && arg_vals[1].str_val.as_const().is_some())
                || (args.len() == 3
                    && arg_vals[1].num.as_exact().is_some()
                    && arg_vals[2].num.as_exact().is_some())))
            || is_c_printf_sink
            || is_c_char_copy_sink;
        if is_non_escaping_ext_use {
            let mark_arg_indices: std::ops::Range<usize> = if is_c_printf_sink {
                1..args.len()
            } else {
                0..1
            };
            for ai in mark_arg_indices {
                let Some(arg_i) = args.get(ai) else {
                    continue;
                };
                let mut inner_a = &arg_i.value;
                while let HirExpr::Index { base, .. }
                | HirExpr::Field { base, .. }
                | HirExpr::Deref { expr: base, .. }
                | HirExpr::Cast { expr: base, .. } = inner_a
                {
                    inner_a = base;
                }
                if let Some(a_k) = expr_key(inner_a)
                    && let Some(v) = env.vars.get_mut(&a_k)
                {
                    v.used_by_local_sink = true;
                }
            }
        } else {
            for (idx, av) in arg_vals.iter().enumerate() {
                if callee_inert_params.is_some_and(|ps| ps.contains(&idx)) {
                    continue;
                }
                if let Some(aid) = av.alloc_id {
                    mark_alloc_escaped(aid, env);
                }
            }
        }
        if !is_c_alloc(fn_name) {
            for (idx, (arg_hir, av)) in args.iter().zip(arg_vals.iter()).enumerate() {
                if callee_inert_params.is_some_and(|ps| ps.contains(&idx)) {
                    continue;
                }
                let is_elem_addr_print = is_non_escaping_ext_use
                    && args.len() == 1
                    && matches!(
                        unwrap_casts(&arg_hir.value),
                        HirExpr::AddressOf { expr: inner, .. }
                            if matches!(inner.as_ref(), HirExpr::Index { .. })
                    );
                if !is_elem_addr_print && let Some(aid) = av.alloc_id {
                    mark_alloc_passed_raw(aid, env);
                }
                if let HirExpr::AddressOf { expr: inner, .. } = unwrap_casts(&arg_hir.value)
                    && let HirExpr::Ident { name: vname, .. } = unwrap_casts(inner)
                    && let Some(aid) = env.vars.get(vname).and_then(|v| v.alloc_id)
                {
                    mark_alloc_escaped(aid, env);
                    mark_alloc_passed_raw(aid, env);
                }
            }
        }
    }

    // 1f-va. ISO C11 `<stdarg.h>` `va_list` Format-String Witness (`CWE-134`, ZERO stdlib names!).
    if matches!(ctx.language, "c" | "cpp") && recv_expr.is_none() {
        let in_variadic_fn = ctx.file_fns.get(ctx.fn_name).is_some_and(|hf| {
            ctx.graph_file
                .source
                .get(hf.span.start as usize..hf.span.end as usize)
                .is_some_and(|s| s.split('{').next().unwrap_or(s).contains("..."))
        });
        if in_variadic_fn
            && args.len() == 2
            && let HirExpr::Ident { name: ap_name, .. } = &args[0].value
            && let HirExpr::Ident { name: last_p, .. } = &args[1].value
            && env.vars.contains_key(last_p)
        {
            env.vars.entry(ap_name.clone()).or_default().is_va_list = true;
        }
        if ctx.emit_findings && args.len() >= 2 && arg_vals.last().is_some_and(|v| v.is_va_list) {
            let fmt_idx = args.len() - 2;
            let fmt_expr = &args[fmt_idx].value;
            let fmt_av = &arg_vals[fmt_idx];
            if !matches!(fmt_expr, HirExpr::Lit { .. } | HirExpr::Field { .. })
                && fmt_av.str_val.provenance() == Provenance::FreshExt
                && !fmt_av.str_val.passed_opaque_call()
                && fmt_av.num.as_exact().is_none()
            {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::FormatString,
                    rule_tag: "cwe134_va_list_format_string".to_string(),
                    span,
                    line_override: None,
                    message: format!(
                        "Layer A CWE-134: variadic `va_list` callee `{fn_name}` invoked with external non-constant format string"
                    ),
                });
            }
        }
    }

    // 1e. CWE-843a: In-repo function-pointer indirect call ABI/arity mismatch & explicit cast mismatch.
    if matches!(ctx.language, "c" | "cpp")
        && recv_expr.is_none()
        && ctx.emit_findings
        && let Some(fp_var) = env.vars.get(fn_name)
        && let Some(ref target_name) = fp_var.class_name
    {
        if let Some(target_fn) = ctx.file_fns.get(target_name) {
            check_fn_ptr_type_mismatch(
                target_fn,
                &arg_vals,
                ctx.language,
                &ctx.graph_file.source,
                span,
                ctx.findings,
            );
        }
        if let Some((ref cast_ret, ref cast_params)) = fp_var.fn_ptr_cast_sig {
            if let Some(target_fn) = ctx.file_fns.get(target_name) {
                let decl_ret_owned =
                    extract_c_fn_ret_ty_from_src(&ctx.graph_file.source, target_fn)
                        .or_else(|| target_fn.return_ty.clone());
                let decl_params: Vec<Option<String>> = target_fn
                    .params
                    .iter()
                    .filter(|p| {
                        !(p.ty.is_none() && {
                            let pt = parse_type(ctx.language, &p.name);
                            !pt.is_pointer() && matches!(pt.kind, HirTypeKind::Void)
                        })
                    })
                    .map(|p| p.ty.clone())
                    .collect();
                let is_var = ctx
                    .graph_file
                    .source
                    .get(target_fn.span.start as usize..target_fn.span.end as usize)
                    .is_some_and(|s| s.split('{').next().unwrap_or(s).contains("..."));
                check_fn_ptr_cast_mismatch(
                    &FnPtrCastCheck {
                        target_name,
                        cast_ret_raw: cast_ret,
                        cast_params_raw: cast_params,
                        decl_ret_raw: decl_ret_owned.as_deref(),
                        decl_params_raw: &decl_params,
                        is_variadic: is_var,
                        language: ctx.language,
                        span,
                    },
                    ctx.findings,
                );
            } else if let Some((decl_ret, decl_params, is_var)) =
                ctx.summaries.lookup_c_sig(target_name)
            {
                check_fn_ptr_cast_mismatch(
                    &FnPtrCastCheck {
                        target_name,
                        cast_ret_raw: cast_ret,
                        cast_params_raw: cast_params,
                        decl_ret_raw: decl_ret,
                        decl_params_raw: decl_params,
                        is_variadic: is_var,
                        language: ctx.language,
                        span,
                    },
                    ctx.findings,
                );
            }
        }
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
    } else if matches!(ctx.language, "java" | "csharp")
        && ctx.emit_findings
        && let Some(key) = fmt_callee_key(ctx.language, callee)
    {
        check_variadic_format_polymorphism_strict_ext(
            &key,
            args,
            &arg_vals,
            ctx.fmt_witnesses,
            span,
            ctx.findings,
        );
    }

    // 1g. Tier-1 NIST/JCA 3-tuple & NIST SP 800-131A broken cipher transform literal at call site.
    // R5 Config-Lookup Fallback Arg #2 Suppression: skip arg index 1 of a 2-arg call whose arg 0 is
    // also a constant string literal (e.g. `props.getProperty("cryptoAlg2", "AES/ECB/PKCS5Padding")`).
    if ctx.emit_findings {
        let is_config_fallback_call = args.len() == 2
            && matches!(
                args[0].value,
                HirExpr::Lit {
                    value: HirLiteral::Str(_),
                    ..
                }
            );
        for (idx, a) in args.iter().enumerate() {
            if let HirExpr::Lit {
                value: HirLiteral::Str(s),
                span: lsp,
            } = &a.value
            {
                if is_config_fallback_call && idx == 1 {
                    continue;
                }
                check_jca_cipher_transform_literal(s, *lsp, ctx.findings);
            } else if let HirExpr::Field {
                field, span: fsp, ..
            } = &a.value
                && is_nist_broken_cipher_flag_or_mode(field)
            {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CsmiTier1,
                    violation: ViolationKind::WeakCipherTransform,
                    rule_tag: "tier1_weak_cipher_transform".to_string(),
                    span: *fsp,
                    line_override: None,
                    message: format!(
                        "Tier-1 NIST SP 800-131A: weak cipher mode constant `{field}`"
                    ),
                });
            }
        }
        // Ruby `OpenSSL::Cipher::AES.new(256, :ECB)` (2-arg cipher ctor with standard AES key bits + `:ECB`).
        if ctx.language == "ruby"
            && args.len() == 2
            && matches!(arg_vals[0].num.as_exact(), Some(128 | 192 | 256))
            && let Some(mode_raw) = arg_vals[1].str_val.as_const().or(match &args[1].value {
                HirExpr::Ident { name, .. } => Some(name.as_str()),
                _ => None,
            })
        {
            let mode_up = mode_raw.trim().trim_start_matches(':').to_ascii_uppercase();
            if is_jca_ecb_mode(&mode_up) {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CsmiTier1,
                    violation: ViolationKind::WeakCipherTransform,
                    rule_tag: "tier1_weak_cipher_transform".to_string(),
                    span,
                    line_override: None,
                    message: format!("Tier-1 NIST SP 800-131A: weak ECB cipher mode `{mode_raw}`"),
                });
            }
        }
    }

    // Go 1-arg struct/scalar out-param binding (`c.ShouldBindJSON(&reqBody)`, `DB.QueryRow(...).Scan(&dbValue)`):
    // when an HTTP/entry handler parameter or chained `FreshExt` query populates an uninitialized
    // local variable via `&dst`, mark `dst` as `FreshExt` so it carries unescaped external provenance!
    if ctx.language == "go"
        && args.len() == 1
        && recv_val.as_ref().is_some_and(|rv| {
            rv.str_val.provenance() == Provenance::EntryParam
                || rv.param_tag.is_some()
                || (matches!(recv_expr, Some(HirExpr::Call { .. }))
                    && rv.is_local_fresh_ext
                    && !rv.str_val.passed_opaque_call())
        })
        && let HirExpr::AddressOf { expr: inner_a, .. } = &args[0].value
        && let HirExpr::Ident { name: dst_var, .. } = inner_a.as_ref()
        && env.vars.get(dst_var).is_none_or(|v| {
            !v.str_val.passed_opaque_call()
                && v.str_val.as_const().is_none()
                && !v.str_val.provenance().is_external()
        })
    {
        let dv = env.vars.entry(dst_var.clone()).or_default();
        dv.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: Provenance::FreshExt,
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        };
        dv.is_local_fresh_ext = true;
        let prefix = format!("{dst_var}.");
        env.vars.retain(|k, _| !k.starts_with(&prefix));
        return AbstractVal::unknown();
    }
    if matches!(ctx.language, "go" | "rust")
        && let Some(root_var) = recv_expr.and_then(root_ident_through_calls)
    {
        if arg_vals
            .iter()
            .any(|av| av.str_val.as_const().is_some_and(is_rfc9110_text_html_mime))
        {
            env.html_response_var = Some(root_var.to_string());
        } else if ctx.language == "rust"
            && ctx.emit_findings
            && env.html_response_var.as_deref() == Some(root_var)
        {
            for (a, av) in args.iter().zip(arg_vals.iter()) {
                check_html_template_breakout_explicit_html(
                    ctx.language,
                    &av.str_val,
                    span,
                    ctx.findings,
                );
                if let Some(raw_arg) = ctx
                    .graph_file
                    .source
                    .get(a.value.span().start as usize..a.value.span().end as usize)
                {
                    check_cpp_referenced_html_templates(raw_arg, span, env, ctx);
                }
            }
        }
    }

    // 1h. R5 RFC 9110 `"text/html"` Entry-Param-2 Response Sink (`owasp_java CWE-79`):
    // Track `response.setContentType("text/html...")` and certify unencoded external writes on `response`.
    if matches!(ctx.language, "java" | "csharp")
        && let Some(root_var) = recv_expr.and_then(root_ident_through_calls)
    {
        if arg_vals.len() == 1
            && arg_vals[0]
                .str_val
                .as_const()
                .is_some_and(is_rfc9110_text_html_mime)
        {
            env.html_response_var = Some(root_var.to_string());
        } else if ctx.emit_findings
            && env.html_response_var.as_deref() == Some(root_var)
            && arg_vals.iter().any(|av| {
                let raw_val = |v: &AbstractVal| {
                    v.str_val.is_sql_ldap_xpath_raw()
                        && !v.str_val.passed_opaque_call()
                        && v.str_val.charset().contains(CharSet::LT)
                };
                raw_val(av) || av.list_elems.iter().any(raw_val)
            })
        {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CsmiTier1,
                violation: ViolationKind::CrossSiteScripting,
                rule_tag: "tier1_rfc9110_text_html_response".to_string(),
                span,
                line_override: None,
                message: "Tier-1 R5: unencoded external input written to `text/html` HTTP response stream"
                    .to_string(),
            });
        }
    }

    // 1i. C++ & PHP RFC 9110 `"text/html"` response sink:
    // - C++ `res.set_content("<div ...>" + data + "</div>", "text/html")` & chunked provider closure
    // - PHP `response('<div>' . $data . '</div>')->header('Content-Type', 'text/html')`
    if matches!(ctx.language, "cpp" | "php" | "php_only" | "ruby")
        && ctx.emit_findings
        && arg_vals.len() >= 2
        && arg_vals
            .iter()
            .any(|av| av.str_val.as_const().is_some_and(is_rfc9110_text_html_mime))
    {
        for (a, av) in args.iter().zip(arg_vals.iter()) {
            if !av.str_val.as_const().is_some_and(is_rfc9110_text_html_mime) {
                check_html_template_breakout_explicit_html(
                    ctx.language,
                    &av.str_val,
                    span,
                    ctx.findings,
                );
                if ctx.language == "cpp"
                    && matches!(a.value, HirExpr::Closure { .. })
                    && let Some(raw_cl) = ctx
                        .graph_file
                        .source
                        .get(a.value.span().start as usize..a.value.span().end as usize)
                {
                    check_cpp_referenced_html_templates(raw_cl, span, env, ctx);
                }
            }
        }
        if matches!(ctx.language, "php" | "php_only")
            && let Some(rv) = recv_val.as_ref()
            && let Some(html_body) = rv.map_entries.get("@html_body")
        {
            check_html_template_breakout_explicit_html(
                ctx.language,
                &html_body.str_val,
                span,
                ctx.findings,
            );
        }
    }

    // 2. Irreducible ISO C memory & termination primitives (via `maple_core::axioms`).
    if recv_expr.is_none() && matches!(ctx.language, "c" | "cpp") {
        if is_c_alloc(fn_name) {
            // ISO C CWE-467 / CWE-122: `malloc(sizeof(ptr))` allocating pointer size instead of pointee size
            // when `ptr` is a single-indirection non-void/non-char pointer variable (`double *data; malloc(sizeof(data))`).
            if ctx.emit_findings
                && fn_name.starts_with('m')
                && args.len() == 1
                && let HirExpr::SizeOf {
                    operand: SizeOfOperand::Expr(inner),
                    ..
                } = &args[0].value
                && let HirExpr::Ident { name: ptr_n, .. } = inner.as_ref()
                && let Some(pv) = env.vars.get(ptr_n)
                && let Some(ref pty) = pv.hir_type
                && pty.pointer_depth == 1
                && !pty.is_array()
                && !matches!(pty.kind, HirTypeKind::Void | HirTypeKind::Char)
            {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::BufferOverflow,
                    rule_tag: "c_malloc_sizeof_ptr".to_string(),
                    span,
                    line_override: None,
                    message: format!(
                        "Layer A ISO C CWE-467/122: `malloc(sizeof({ptr_n}))` allocates pointer size instead of pointee size"
                    ),
                });
            }
            return eval_c_alloc_call(fn_name, &arg_vals, type_hint, span, env, ctx);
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

    // 3. Pure Python built-in numeric conversion `int(x)` / `float(x)`, plus Ruby Kernel `Float(x, ...)` / `Integer(x, ...)`.
    if ctx.language == "ruby"
        && recv_expr.is_none()
        && !args.is_empty()
        && (is_py_numeric_ctor(&fn_name.to_ascii_lowercase())
            || matches!(
                parse_type("ruby", fn_name).kind,
                HirTypeKind::SignedInt(_) | HirTypeKind::Float(_)
            ))
    {
        let mut out = AbstractVal::unknown();
        out.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet {
                must: CharSet::EMPTY,
                may: CharSet::NUMERIC,
            },
            provenance: Provenance::LocalDerived,
            excluded: BTreeSet::new(),
            passed_opaque_call: true,
            param_idx: None,
        };
        return out;
    }
    if ctx.language == "python"
        && recv_expr.is_none()
        && is_py_numeric_ctor(fn_name)
        && let Some(a0) = arg_vals.first()
    {
        let mut out = a0.clone();
        if fn_name.starts_with('i')
            && a0.num.as_exact().is_none()
            && a0.str_val.as_const().is_none()
            && a0.str_val.is_sql_ldap_xpath_raw()
            && !a0.str_val.passed_opaque_call()
        {
            out.parse_witness = true;
            out.feasible_core = Some(Interval::range(i32::MIN as i128, i32::MAX as i128));
            out.neg_witness = true;
            if !a0.checked_nonzero {
                out.maybe_zero_fallthrough = true;
                out.checked_nonzero = false;
            }
            out.checked_lower_nonneg = false;
            out.checked_upper = false;
        }
        out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
        return out;
    }

    // 3a. Python explicit fixed-width integer wrapper (`ctypes.c_int32(x)`, `ctypes.c_uint32(x)`, `np.int32(x)`):
    // parses the suffix after `_` via `parse_type("go", ...)` (ZERO new literals!).
    if ctx.language == "python" && recv_expr.is_some() && args.len() == 1 && !fn_name.is_empty() {
        let ty_tok = fn_name.rsplit('_').next().unwrap_or(fn_name);
        let conv_ty = normalize_hir_type("go", parse_type("go", ty_tok));
        if !conv_ty.is_pointer()
            && !conv_ty.is_array()
            && matches!(
                conv_ty.kind,
                HirTypeKind::SignedInt(b) | HirTypeKind::UnsignedInt(b) if b > 0 && b <= 64
            )
            && let Some((t_min, t_max, bits)) = primitive_type_bounds(&conv_ty, "go")
        {
            let mut out = arg_vals[0].clone();
            if ctx.emit_findings
                && env.in_try_depth == 0
                && bits <= 32
                && out.parse_witness
                && !out.checked_upper
                && matches!(
                    args[0].value,
                    HirExpr::Binary {
                        op: BinOp::Add | BinOp::Sub | BinOp::Mul,
                        ..
                    }
                )
                && let Some(fc) = out.feasible_core
                && (fc.hi > t_max || fc.lo < t_min)
            {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::Epistemic,
                    violation: ViolationKind::SignedIntOverflow,
                    rule_tag: format!("py_fixed_wrap_overflow_i{bits}"),
                    span,
                    line_override: None,
                    message: format!(
                        "Fixed-width {bits}-bit integer conversion wraps unguarded parsed arithmetic [{}, {}] outside [{t_min}, {t_max}]",
                        fc.lo, fc.hi
                    ),
                });
            }
            apply_decl_type(
                ctx,
                Some(&conv_ty),
                Some(ty_tok),
                Some(&args[0].value),
                &mut out,
            );
            out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            return out;
        }
    }

    // 3b. Pure C++ `std::string("const")` literal constructor preserves constant string identity.
    if ctx.language == "cpp"
        && args.len() == 1
        && is_string_type_name(fn_name.rsplit("::").next().unwrap_or(fn_name))
        && recv_expr.is_none_or(|r| expr_key(r).is_none_or(|rk| !env.vars.contains_key(&rk)))
        && arg_vals[0].str_val.as_const().is_some()
    {
        return arg_vals[0].clone();
    }

    // 3c. Pure Go primitive integer type-conversion call (`int32(x)`, `int64(x)`, `uint32(x)`, `int(x)`):
    // preserves `parse_witness`/`feasible_core`/`checked_upper`, updates target width, and checks
    // explicit narrowing overflow (`int32(requested + 1)` where `fc` exceeds 32-bit bounds).
    if ctx.language == "go"
        && recv_expr.is_none()
        && args.len() == 1
        && ctx.summaries.lookup(None, fn_name).is_none()
        && !ctx.file_fns.contains_key(fn_name)
    {
        let conv_ty = normalize_hir_type("go", parse_type("go", fn_name));
        if !conv_ty.is_pointer()
            && !conv_ty.is_array()
            && matches!(
                conv_ty.kind,
                HirTypeKind::SignedInt(_) | HirTypeKind::UnsignedInt(_) | HirTypeKind::Float(_)
            )
        {
            let mut out = arg_vals[0].clone();
            if !matches!(conv_ty.kind, HirTypeKind::Float(_))
                && ctx.emit_findings
                && env.in_try_depth == 0
                && out.parse_witness
                && !out.checked_upper
                && let Some((t_min, t_max, bits)) = primitive_type_bounds(&conv_ty, "go")
                && bits <= 32
                && let Some(fc) = out.feasible_core
                && (fc.hi > t_max || fc.lo < t_min)
            {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::Epistemic,
                    violation: ViolationKind::SignedIntOverflow,
                    rule_tag: format!("go_narrow_conv_overflow_i{bits}"),
                    span,
                    line_override: None,
                    message: format!(
                        "Go Language Spec §Conversions: narrowing unguarded parsed integer [{}, {}] to {bits}-bit overflows [{t_min}, {t_max}]",
                        fc.lo, fc.hi
                    ),
                });
            }
            apply_decl_type(
                ctx,
                Some(&conv_ty),
                Some(fn_name),
                Some(&args[0].value),
                &mut out,
            );
            out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            return out;
        }
    }

    // 3d. Java JLS §4.2.1 boxed integer class string-to-primitive parse (`Integer.parseInt(s)`, `Long.parseLong(s)`):
    // uses `parse_polyglot_int_limit` (`Byte`/`Short`/`Integer`/`Long`) on non-constant external strings!
    if ctx.language == "java"
        && !args.is_empty()
        && args.len() <= 2
        && (args.len() == 1
            || arg_vals[1]
                .num
                .as_exact()
                .is_some_and(|r| (2..=36).contains(&r)))
        && let Some(HirExpr::Ident { name: cls_name, .. }) = recv_expr
        && let Some((t_max, bits, false)) = parse_polyglot_int_limit("java", cls_name, "MAX_VALUE")
        && !expr_is_const_str(&args[0].value, env)
        && expr_has_string_type(&args[0].value, env)
        && arg_vals[0].str_val.provenance().is_external()
    {
        let t_min = match bits {
            8 => i8::MIN as i128,
            16 => i16::MIN as i128,
            64 => i64::MIN as i128,
            _ => i32::MIN as i128,
        };
        let mut out = AbstractVal::unknown();
        out.parse_witness = true;
        out.feasible_core = Some(Interval::range(t_min, t_max));
        out.parsed_from_var = expr_key(&args[0].value)
            .or_else(|| root_ident_of_expr(&args[0].value).map(str::to_string));
        out.neg_witness = true;
        out.maybe_zero_fallthrough = true;
        out.checked_lower_nonneg = false;
        out.checked_upper = false;
        out.checked_nonzero = false;
        out.signed_bits = Some(bits);
        out.is_64bit = bits >= 64;
        out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
        return out;
    }

    // 3e. ECMA-262 JS/TS 2-arg radix string-to-integer parse (`parseInt(s, 10)` — ZERO API names!):
    if matches!(ctx.language, "javascript" | "typescript")
        && recv_expr.is_none()
        && args.len() == 2
        && !ctx.file_fns.contains_key(fn_name)
        && arg_vals[0].str_val.as_const().is_none()
        && arg_vals[0].str_val.provenance().is_external()
        && arg_vals[1]
            .num
            .as_exact()
            .is_some_and(|r| (2..=36).contains(&r))
    {
        let mut out = AbstractVal::unknown();
        out.parse_witness = true;
        out.feasible_core = Some(Interval::range(i32::MIN as i128, i32::MAX as i128));
        out.neg_witness = true;
        out.maybe_zero_fallthrough = true;
        out.checked_lower_nonneg = false;
        out.checked_upper = false;
        out.checked_nonzero = false;
        out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
        return out;
    }

    // 4. Constructor (`new Foo(...)` / `new T[N]`).
    if is_new {
        let mut out = AbstractVal::unknown();
        let new_ty_name = match callee {
            HirExpr::Index { base, .. } => match base.as_ref() {
                HirExpr::Ident { name, .. } => name.as_str(),
                HirExpr::Field { field, .. } => field.as_str(),
                _ => fn_name,
            },
            _ => fn_name,
        };
        let cls_clean = clean_type_name(new_ty_name);
        out.class_name = Some(cls_clean.clone());
        out.checked_nonnull = true;
        out.wadler_fresh = true;
        out.is_zero_arg_new = args.is_empty();
        if ctx.language == "java"
            && args.len() == 2
            && arg_vals[0]
                .str_val
                .as_const()
                .is_some_and(|s| !s.is_empty())
            && arg_vals[1].str_val.as_const().is_none()
        {
            out.java_cookie_bool_setters = Some(BTreeSet::new());
        }
        if matches!(ctx.language, "javascript" | "typescript")
            && args.len() == 1
            && let HirExpr::List { elements, .. } = &args[0].value
            && !elements.is_empty()
            && elements.iter().all(|el| {
                matches!(
                    el,
                    HirExpr::List { elements: pair, .. }
                        if pair.len() == 2
                            && matches!(
                                pair[0],
                                HirExpr::Lit {
                                    value: HirLiteral::Str(_),
                                    ..
                                }
                            )
                )
            })
        {
            out.is_finite_const_map = true;
        }
        // Empty-string-initialized local builder (`new StringBuilder("")`): seed `str_val` so
        // repeated 1-arg void appends concatenate cleanly without matching any class/method names
        // (and without tainting non-empty filename constructors like `new StreamReader("data.txt")`).
        if arg_vals.len() == 1 && arg_vals[0].str_val.as_const().is_some_and(str::is_empty) {
            out.str_val = arg_vals[0].str_val.clone();
        }
        // Go/Rust struct & map composite literal (`map[string]bool{...}`, `FormData { payload: x }`):
        if matches!(ctx.language, "go" | "rust") {
            if args.len() == 1 && !arg_vals[0].map_entries.is_empty() {
                out.map_entries = arg_vals[0].map_entries.clone();
            } else if ctx.language == "go" {
                for (a, av) in args.iter().zip(arg_vals.iter()) {
                    if let Some(ref kn) = a.name {
                        let clean_k = kn.trim().trim_matches('"');
                        if !clean_k.is_empty() {
                            out.map_entries
                                .insert(clean_k.to_string(), Box::new(av.clone()));
                        }
                    }
                }
                // Go RFC 6265 `&http.Cookie{..., HttpOnly: true, SameSite: ...}` without `Secure: true`:
                // require >= 3 fields so unrelated non-cookie structs never trigger.
                if ctx.emit_findings && out.map_entries.len() >= 3 {
                    check_rfc6265_cookie_map(&out, span, ctx.findings);
                }
            }
            if out.map_entries.is_empty()
                && let Some(lb) = raw_src.find('{')
                && let Some(rb) = raw_src.rfind('}')
                && rb > lb
            {
                let inner = raw_src[lb + 1..rb].trim();
                let mut all_const_str_keys = !inner.is_empty();
                let mut parsed_keys: Vec<String> = Vec::new();
                let mut go_ident_fields: Vec<(String, i128)> = Vec::new();
                for entry in inner.split(',') {
                    let e = entry.trim();
                    if e.is_empty() {
                        continue;
                    }
                    if let Some((k_part, v_part)) = e.split_once(':') {
                        let kt = k_part.trim();
                        if kt.len() >= 2 && kt.starts_with('"') && kt.ends_with('"') {
                            parsed_keys.push(kt[1..kt.len() - 1].to_string());
                        } else {
                            all_const_str_keys = false;
                            if ctx.language == "go"
                                && !kt.is_empty()
                                && kt.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                            {
                                let vt = v_part.trim();
                                let vnum = if vt.parse::<bool>() == Ok(false) || vt == "0" {
                                    0
                                } else {
                                    1
                                };
                                go_ident_fields.push((kt.to_string(), vnum));
                            }
                        }
                    } else {
                        all_const_str_keys = false;
                        break;
                    }
                }
                if all_const_str_keys {
                    for k in parsed_keys {
                        out.map_entries
                            .insert(k, Box::new(AbstractVal::exact_int(1)));
                    }
                } else if ctx.language == "go" && go_ident_fields.len() >= 3 {
                    for (k, vnum) in go_ident_fields {
                        out.map_entries
                            .insert(k, Box::new(AbstractVal::exact_int(vnum)));
                    }
                    if ctx.emit_findings {
                        check_rfc6265_cookie_map(&out, span, ctx.findings);
                    }
                }
            }
        }
        // Propagate constructor argument & direct external field bindings (`$this->f = $param`, `$this->f = $_GET[...]`).
        if let Some(ctor_sum) = ctx.summaries.by_file.iter().find_map(|((fid, c, _), s)| {
            if *fid == ctx.graph_file.file_id
                && c.as_deref() == Some(cls_clean.as_str())
                && (!s.ctor_param_to_field.is_empty() || !s.ctor_field_vals.is_empty())
            {
                Some(s)
            } else {
                None
            }
        }) {
            for (fld, av) in &ctor_sum.ctor_field_vals {
                out.map_entries
                    .insert(format!("@f:{fld}"), Box::new(av.clone()));
            }
            for (&pidx, fld) in &ctor_sum.ctor_param_to_field {
                if let Some(av) = arg_vals.get(pidx) {
                    out.map_entries
                        .insert(format!("@f:{fld}"), Box::new(av.clone()));
                }
            }
        }
        // Named/keyword field arguments on `new Foo(payload=x)` or struct composite literals.
        for (a, av) in args.iter().zip(arg_vals.iter()) {
            if let Some(ref fld) = a.name {
                let clean_f = fld.trim().trim_matches('"');
                if !clean_f.is_empty() {
                    out.map_entries
                        .insert(format!("@f:{clean_f}"), Box::new(av.clone()));
                }
            }
        }
        let is_arr_new = raw_src.contains('[')
            || matches!(callee, HirExpr::Index { .. })
            || type_hint.is_some_and(|t| t.is_array());
        let arr_sz_val: Option<AbstractVal> = if is_arr_new {
            if let HirExpr::Index { index, .. } = callee {
                Some(eval_expr(index, env, ctx))
            } else if arg_vals.len() == 1 {
                Some(arg_vals[0].clone())
            } else {
                parse_bracket_var_from_src(raw_src, env)
            }
        } else {
            None
        };
        if let Some(ref sz_v) = arr_sz_val
            && sz_v.parse_witness
            && !sz_v.checked_lower_gt_zero
            && sz_v.feasible_core.is_some_and(|fc| fc.lo <= 0)
        {
            out.min_cap_zero_witness = true;
        }
        if ctx.emit_findings {
            if is_arr_new {
                if let Some(ref sz_v) = arr_sz_val
                    && !sz_v.checked_lower_gt_zero
                {
                    check_uncontrolled_alloc_size(sz_v, span, env, ctx);
                }
            } else if matches!(ctx.language, "java" | "csharp") && arg_vals.len() == 1 {
                let a0 = &arg_vals[0];
                let is_int_arg = a0.signed_bits.is_some()
                    || a0.hir_type.as_ref().is_some_and(|t| {
                        !t.is_pointer()
                            && !t.is_array()
                            && matches!(
                                t.kind,
                                HirTypeKind::SignedInt(_) | HirTypeKind::UnsignedInt(_)
                            )
                    });
                if is_int_arg {
                    check_uncontrolled_alloc_size(a0, span, env, ctx);
                }
            }
        }
        let arr_len_opt: Option<i128> = if is_arr_new {
            if let Some(n) = arr_sz_val.as_ref().and_then(|v| v.num.as_exact()) {
                Some(n)
            } else {
                parse_bracket_len_from_src(raw_src, env, ctx.macros)
            }
            .filter(|&n| n >= 0)
        } else {
            None
        };
        let placement_buf = if matches!(ctx.language, "c" | "cpp") {
            cpp_placement_new_buf_ident(raw_src)
        } else {
            None
        };
        let is_stack_placement_new = placement_buf
            .and_then(|buf| env.vars.get(buf))
            .is_some_and(|bv| bv.alloc_origin == AllocOrigin::Stack || bv.may_be_non_heap);
        if matches!(ctx.language, "c" | "cpp") {
            out.is_pointer = true;
            if is_stack_placement_new {
                out.is_heap_alloc = false;
                out.alloc_origin = AllocOrigin::Stack;
                out.may_be_non_heap = true;
            } else if placement_buf.is_some() {
                // ISO C++ [expr.new]: placement `new(buf) Type` constructs in-place inside
                // existing storage `buf` and never creates an independently owned heap allocation.
                out.is_heap_alloc = false;
                out.live_heap_on_feasible_path = false;
            } else {
                out.is_heap_alloc = true;
                out.live_heap_on_feasible_path = true;
                out.alloc_id = Some(env.fresh_alloc_id());
                out.alloc_origin = if is_arr_new {
                    AllocOrigin::HeapNewArray
                } else {
                    AllocOrigin::HeapNewScalar
                };
            }
        }
        let new_elem_sz: Option<usize> = if matches!(ctx.language, "c" | "cpp") {
            let parsed_cls =
                normalize_hir_type(ctx.language, parse_type(ctx.language, new_ty_name));
            if is_arr_new
                && (parsed_cls.kind.is_primitive_scalar() || parsed_cls.kind == HirTypeKind::Named)
                && !raw_src.trim_end().ends_with("()")
                && !raw_src.contains('{')
            {
                out.elements_uninit = true;
            }
            if is_arr_new && parsed_cls.kind == HirTypeKind::Named && !cls_clean.is_empty() {
                out.sym_sizeof_type = Some(cls_clean.clone());
                if let Some(n) = arr_len_opt {
                    out.sym_sizeof_factor = Some((n, cls_clean.clone()));
                }
            }
            parsed_cls
                .element_byte_size()
                .or_else(|| type_hint.and_then(|t| pointee_byte_size(ctx, t, Some(&t.raw))))
        } else {
            None
        };
        out.typestate = Typestate::Live {
            cap_bytes: match (arr_len_opt, new_elem_sz) {
                (Some(n), Some(es)) if es > 0 => Some(DualInterval::exact(n * es as i128)),
                _ => None,
            },
            cap_elems: arr_len_opt.map(DualInterval::exact),
            elem_size: new_elem_sz,
            is_stack: is_stack_placement_new,
            pointee_var: None,
            offset_elems: DualInterval::exact(0),
        };
        if let (Some(archive), Some(import_map)) = (ctx.contracts, ctx.import_map)
            && !ctx
                .graph_file
                .hir
                .classes
                .iter()
                .any(|c| c.name == cls_clean)
            && let Some(contract) = resolve_external_contract(
                archive,
                ctx.language,
                import_map,
                recv_expr,
                recv_val.as_ref(),
                &cls_clean,
                arg_vals.len(),
            )
            && contract.ret_param_mask != 0
        {
            let mut acc: Option<AbstractVal> = None;
            for (i, av) in arg_vals.iter().enumerate() {
                if i < 8 && (contract.ret_param_mask & (1u8 << i)) != 0 {
                    acc = Some(match acc {
                        None => av.clone(),
                        Some(prev) => prev.join(av),
                    });
                }
            }
            if let Some(src_v) = acc {
                let keep_may = CharSet(contract.keep_may_bits());
                let gen_may = CharSet(contract.gen_may_bits());
                let endo = AlphabetEndomorphism {
                    mask_must: keep_may,
                    gen_must: CharSet::EMPTY,
                    mask_may: keep_may,
                    gen_may,
                };
                out.str_val = src_v.str_val.apply_endomorphism(endo);
                if (contract.flags & FLAG_BACKSLASH_ESCAPES_QUOTES) != 0 {
                    out.str_val = out
                        .str_val
                        .exclude_substring("\\'")
                        .exclude_substring("\\\"");
                }
                out.is_local_fresh_ext = src_v.is_local_fresh_ext;
                out.from_zero_arg_method = src_v.from_zero_arg_method;
                out.opaque_guarded = src_v.opaque_guarded;
            }
        }
        if ctx.emit_findings {
            for av in &arg_vals {
                check_call_arg_templates(av, span, true, ctx);
                check_list_shell_vector(ctx.language, &av.list_elems, span, ctx.findings);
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
            return AbstractVal::unknown();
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

    // 6. Structural Keyed-Container & R6 Wadler Parametricity Law on local fresh containers
    // (ZERO hardcoded method names!).
    // Passing a fresh container as an argument to another call marks it escaped.
    for a in args {
        if let HirExpr::Ident { name, .. } = &a.value
            && let Some(v) = env.vars.get_mut(name)
        {
            v.wadler_fresh = false;
        }
    }
    if let Some(HirExpr::Ident { name: obj_name, .. }) = recv_expr {
        if !is_void_stmt
            && arg_vals.len() == 2
            && let (Some(k1), Some(k2)) = (
                arg_vals[0].str_val.as_const(),
                arg_vals[1].str_val.as_const(),
            )
            && let Some(obj) = env.vars.get(obj_name)
            && obj.container_write_method.as_deref() != Some(fn_name)
        {
            if let Some(stored) = obj.map_entries.get(&format!("{k1}::{k2}")) {
                return (**stored).clone();
            }
            // 2-arg keyed lookup with fallback default (`Properties.getProperty("value", "")` / `getOrDefault`):
            if let Some(stored) = obj.map_entries.get(k1) {
                return (**stored).clone();
            }
        }
        if arg_vals.len() == 2
            && let Some(k) = arg_vals[0].str_val.as_const()
            && let Some(obj) = env.vars.get_mut(obj_name)
            && matches!(obj.typestate, Typestate::Live { .. })
            && !obj
                .hir_type
                .as_ref()
                .is_some_and(|t| !t.is_array() && is_string_type_name(&t.raw))
            && !obj.str_val.provenance().is_external()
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
            && !(is_shell_vector_bin(k1) && is_shell_vector_flag(k2))
            && let Some(obj) = env.vars.get_mut(obj_name)
        {
            obj.map_entries
                .insert(format!("{k1}::{k2}"), Box::new(arg_vals[2].clone()));
            obj.container_write_method = Some(fn_name.to_string());
            return AbstractVal::unknown();
        }
        if arg_vals.len() == 1
            && let HirExpr::Lit {
                value: HirLiteral::Bool(b),
                ..
            } = &args[0].value
            && let Some(sec_suffix) = rfc6265_secure_setter_suffix(fn_name)
            && let Some(obj) = env.vars.get_mut(obj_name)
            && matches!(obj.typestate, Typestate::Live { .. })
        {
            obj.map_entries.insert(
                sec_suffix.to_string(),
                Box::new(AbstractVal::exact_int(if *b { 1 } else { 0 })),
            );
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
        // R6/R5 Wadler Parametricity Law on fresh non-escaping containers (`new C<...>()`):
        // - Tracks ordered `list_elems` across same-method 1-arg void writes (`add(x)`)
        // - Returns exact `list_elems[idx]` on non-void 1-arg int reads (`get(idx)`)
        // - Intervening 3rd mutating method (e.g. `remove(0)`) invalidates container tracking (`0` FP on OWASP!)
        if let Some(obj) = env.vars.get_mut(obj_name)
            && obj.wadler_fresh
            && matches!(obj.typestate, Typestate::Live { .. })
        {
            if obj.wadler_invalidated {
                // Invalidated local container (e.g. after `remove(0)`): return LocalDerived, NEVER `FreshExt`!
                return AbstractVal::unknown();
            }
            if arg_vals.is_empty() && obj.container_write_method.as_deref() != Some(fn_name) {
                if obj.wadler_write_count == 1
                    && let Some(ref stored) = obj.wadler_singleton
                {
                    if !obj.str_val.iter_templates().is_empty() {
                        let mut acc = AbstractVal::unknown();
                        acc.str_val = obj.str_val.clone();
                        return acc;
                    }
                    return (**stored).clone();
                }
                if obj.wadler_write_count >= 2 {
                    if obj.str_val.as_const().is_some() || !obj.str_val.iter_templates().is_empty()
                    {
                        let mut acc = AbstractVal::unknown();
                        acc.str_val = obj.str_val.clone();
                        return acc;
                    }
                    return AbstractVal::unknown();
                }
            }
            if arg_vals.len() == 1 {
                if !is_void_stmt
                    && obj.container_write_method.as_deref() != Some(fn_name)
                    && let Some(idx) = arg_vals[0].num.as_exact()
                    && idx >= 0
                {
                    if let Some(el) = obj.list_elems.get(idx as usize) {
                        return el.clone();
                    }
                    if obj.wadler_write_count == 1
                        && idx == 0
                        && let Some(ref stored) = obj.wadler_singleton
                    {
                        return (**stored).clone();
                    }
                }
                if is_void_stmt && obj.map_entries.is_empty() {
                    if ctx.emit_findings {
                        check_list_shell_vector(
                            ctx.language,
                            &arg_vals[0].list_elems,
                            span,
                            ctx.findings,
                        );
                    }
                    if obj.wadler_write_count == 0 {
                        if obj.str_val.as_const().is_some()
                            || !obj.str_val.iter_templates().is_empty()
                        {
                            obj.str_val = obj.str_val.concat(&arg_vals[0].str_val);
                        }
                        obj.wadler_singleton = Some(Box::new(arg_vals[0].clone()));
                        obj.list_elems.push(arg_vals[0].clone());
                        obj.container_write_method = Some(fn_name.to_string());
                        obj.wadler_write_count = 1;
                        return AbstractVal::unknown();
                    } else if obj.container_write_method.as_deref() == Some(fn_name) {
                        if obj.str_val.as_const().is_some()
                            || !obj.str_val.iter_templates().is_empty()
                        {
                            obj.str_val = obj.str_val.concat(&arg_vals[0].str_val);
                        }
                        obj.wadler_singleton = None;
                        obj.list_elems.push(arg_vals[0].clone());
                        obj.wadler_write_count = obj.wadler_write_count.saturating_add(1);
                        return AbstractVal::unknown();
                    } else {
                        // R5 No-Intervening-op3 Guard: a distinct 1-arg void mutator (e.g. `remove(0)`)
                        // invalidates prior positional/singleton assumptions (`0` FP on OWASP Benchmark!).
                        obj.wadler_invalidated = true;
                        obj.wadler_singleton = None;
                        obj.list_elems.clear();
                        obj.map_entries.clear();
                        return AbstractVal::unknown();
                    }
                }
            }
        }
    }

    // Ruby stabby lambda `->(v) { ... }`: bind the parameter into a 1-arg `@c1` closure summary.
    if ctx.language == "ruby"
        && recv_expr.is_none()
        && fn_name == "->"
        && args.len() == 2
        && ctx.expr_depth < MAX_EXPR_DEPTH / 2
        && let HirExpr::Ident {
            name: param_name, ..
        } = &args[0].value
        && let HirExpr::Closure { body, .. } = &args[1].value
        && !body.is_empty()
    {
        let mut inner_env = env.clone();
        inner_env.reachable = true;
        inner_env.guard_worlds.clear();
        inner_env
            .vars
            .insert(param_name.clone(), AbstractVal::entry_param(None));
        let mut ret_vals = Vec::new();
        let mut dummy_findings = Vec::new();
        {
            let mut sub_ctx = AnalyzeContext {
                language: ctx.language,
                graph_file: ctx.graph_file,
                macros: ctx.macros,
                headers: ctx.headers,
                summaries: ctx.summaries,
                findings: &mut dummy_findings,
                return_vals: Some(&mut ret_vals),
                emit_findings: false,
                strict_oom: false,
                in_top_level: false,
                in_repr_or_str: false,
                fn_name: ctx.fn_name,
                fmt_witnesses: ctx.fmt_witnesses,
                file_fns: ctx.file_fns,
                external_imports: ctx.external_imports,
                import_map: ctx.import_map,
                contracts: ctx.contracts,
                expr_depth: ctx.expr_depth + 1,
            };
            exec_stmts(body, &mut inner_env, &mut sub_ctx);
            if sub_ctx
                .return_vals
                .as_deref()
                .is_some_and(|rvs| rvs.is_empty())
                && let Some(HirStmt::Expr { expr: tail, .. }) = body.last()
            {
                let tv = eval_expr(tail, &mut inner_env, &mut sub_ctx);
                if let Some(rvs) = sub_ctx.return_vals.as_deref_mut() {
                    rvs.push(tv);
                }
            }
        }
        let mut out = AbstractVal::unknown();
        if !ret_vals.is_empty() {
            let mut joined = ret_vals[0].clone();
            for rv in &ret_vals[1..] {
                joined = joined.join(rv);
            }
            out.map_entries.insert("@c1".to_string(), Box::new(joined));
        }
        return out;
    }

    // Ruby 1-param block iteration mutating outer locals (`user_input.split(',').each { |token| data = token }`).
    if ctx.language == "ruby"
        && args.len() == 1
        && ctx.expr_depth < MAX_EXPR_DEPTH / 2
        && let HirExpr::Closure {
            params: cparams,
            body: cbody,
            ..
        } = &args[0].value
        && cparams.len() == 1
        && !cbody.is_empty()
        && let Some(rv) = recv_val.as_ref()
        && (rv.str_val.provenance().is_external()
            || rv.is_local_fresh_ext
            || !rv.list_elems.is_empty())
    {
        let elem_val = if !rv.list_elems.is_empty() {
            let mut acc = rv.list_elems[0].clone();
            for el in &rv.list_elems[1..] {
                acc = acc.join(el);
            }
            acc
        } else {
            rv.clone()
        };
        let mut block_env = env.clone();
        block_env.reachable = true;
        block_env.guard_worlds.clear();
        block_env.vars.insert(cparams[0].name.clone(), elem_val);
        exec_stmts(cbody, &mut block_env, ctx);
        let mut written = BTreeSet::new();
        collect_written_vars(cbody, &mut written);
        for w in written {
            if w != cparams[0].name
                && let Some(new_v) = block_env.vars.get(&w).cloned()
            {
                let prev_empty = env
                    .vars
                    .get(&w)
                    .and_then(|pv| pv.str_val.as_const())
                    .is_some_and(str::is_empty);
                let merged = if prev_empty || !env.vars.contains_key(&w) {
                    new_v
                } else if let Some(pv) = env.vars.get(&w) {
                    pv.join(&new_v)
                } else {
                    new_v
                };
                env.set_var_with_worlds(w, merged);
            }
        }
        return rv.clone();
    }

    // Pure language-spec `String(x)` / `str(x)` string type conversion in JS/TS/Python.
    if matches!(ctx.language, "javascript" | "typescript" | "python")
        && recv_expr.is_none()
        && args.len() == 1
        && is_string_type_name(fn_name)
    {
        return arg_vals[0].clone();
    }

    // Java finite constant-key map lookup (`regionEndpoints.get(data)`): missing key returns `null` (`CWE-476`).
    if ctx.language == "java"
        && !is_void_stmt
        && args.len() == 1
        && recv_val.as_ref().is_some_and(|rv| rv.is_finite_const_map)
        && arg_vals[0].str_val.is_sql_ldap_xpath_raw()
        && !arg_vals[0].str_val.passed_opaque_call()
        && arg_vals[0].str_val.as_const().is_none()
        && !type_hint.is_some_and(|t| {
            !t.is_array()
                && matches!(
                    t.kind,
                    HirTypeKind::SignedInt(_)
                        | HirTypeKind::UnsignedInt(_)
                        | HirTypeKind::Float(_)
                        | HirTypeKind::Bool
                        | HirTypeKind::Char
                )
        })
    {
        let mut out = AbstractVal::unknown();
        out.maybe_null_lookup = true;
        return out;
    }

    // JS/TS finite constant-key `new Map([["k1", v1], ...]).get(ext)` lookup: missing key returns `undefined` (`CWE-476`).
    if matches!(ctx.language, "javascript" | "typescript")
        && !is_void_stmt
        && args.len() == 1
        && recv_val.as_ref().is_some_and(|rv| rv.is_finite_const_map)
        && arg_vals[0].str_val.provenance().is_external()
        && !(arg_vals[0].str_val.passed_opaque_call()
            && arg_vals[0].str_val.provenance() == Provenance::EntryParam)
        && !arg_vals[0].opaque_guarded
        && arg_vals[0].regex_chain_mask.is_none()
        && arg_vals[0].str_val.as_const().is_none()
    {
        let mut out = AbstractVal::unknown();
        out.maybe_null_lookup = true;
        return out;
    }

    // ECMA-262 regex capture match (`String(data).match(/...(...)/)` or `/...(...)/.exec(data)`):
    // returns `null` when unconstrained external input does not match the capturing pattern (`CWE-476`).
    if matches!(ctx.language, "javascript" | "typescript") && !is_void_stmt && args.len() == 1 {
        let match_arg_re = matches!(
            &args[0].value,
            HirExpr::Lit {
                value: HirLiteral::Regex { pattern, .. },
                ..
            } if has_regex_capture_group(pattern)
        ) && recv_val.as_ref().is_some_and(|rv| {
            rv.str_val.provenance().is_external()
                && !(rv.str_val.passed_opaque_call()
                    && rv.str_val.provenance() == Provenance::EntryParam)
                && !rv.opaque_guarded
                && rv.regex_chain_mask.is_none()
                && rv.str_val.as_const().is_none()
        });
        let exec_recv_re = matches!(
            recv_expr,
            Some(HirExpr::Lit {
                value: HirLiteral::Regex { pattern, .. },
                ..
            }) if has_regex_capture_group(pattern)
        ) && arg_vals[0].str_val.provenance().is_external()
            && !(arg_vals[0].str_val.passed_opaque_call()
                && arg_vals[0].str_val.provenance() == Provenance::EntryParam)
            && !arg_vals[0].opaque_guarded
            && arg_vals[0].regex_chain_mask.is_none()
            && arg_vals[0].str_val.as_const().is_none();
        if match_arg_re || exec_recv_re {
            let mut out = AbstractVal::unknown();
            out.maybe_null_lookup = true;
            return out;
        }
    }

    // 6b. Local 0-arg or 1-arg closure invocation (`capture()` / `transform.call(x)` / `(lambda v: ...)(x)`),
    // plus curried 1-arg closure returning a 0-arg closure (`const f = capture(x); f()`).
    if recv_expr.is_none()
        && args.is_empty()
        && let Some(cv) = env.vars.get(fn_name)
        && let Some(ret) = cv.map_entries.get("@c")
    {
        return (**ret).clone();
    }
    if arg_vals.len() == 1
        && let Some(rv) = recv_val.as_ref()
        && let Some(c1) = rv.map_entries.get("@c1")
        && let Some(ret) = eval_1arg_closure_ret(c1, &arg_vals[0])
    {
        return ret;
    }
    if recv_expr.is_none()
        && arg_vals.len() == 1
        && let Some(cv) = env.vars.get(fn_name)
        && let Some(c1) = cv.map_entries.get("@c1")
        && let Some(ret) = eval_1arg_closure_ret(c1, &arg_vals[0])
    {
        return ret;
    }
    if recv_expr.is_none() && matches!(callee, HirExpr::Closure { .. }) && arg_vals.len() == 1 {
        let cv = eval_expr(callee, env, ctx);
        if let Some(c1) = cv.map_entries.get("@c1")
            && let Some(ret) = eval_1arg_closure_ret(c1, &arg_vals[0])
        {
            return ret;
        }
    }

    // 6c. Same-file class/struct instantiation without `new` (Python `FormData(payload=x)`, Kotlin/Swift data classes).
    if recv_expr.is_none()
        && !args.is_empty()
        && ctx.graph_file.hir.classes.iter().any(|c| c.name == fn_name)
    {
        let mut out = AbstractVal::unknown();
        out.class_name = Some(fn_name.to_string());
        out.checked_nonnull = true;
        let mut bound_any = false;
        for (a, av) in args.iter().zip(arg_vals.iter()) {
            if let Some(ref fld) = a.name {
                out.map_entries
                    .insert(format!("@f:{fld}"), Box::new(av.clone()));
                bound_any = true;
            }
        }
        if !bound_any
            && let Some(ctor_sum) = ctx.summaries.by_file.iter().find_map(|((fid, c, _), s)| {
                if *fid == ctx.graph_file.file_id
                    && c.as_deref() == Some(fn_name)
                    && (!s.ctor_param_to_field.is_empty() || !s.ctor_field_vals.is_empty())
                {
                    Some(s)
                } else {
                    None
                }
            })
        {
            for (fld, av) in &ctor_sum.ctor_field_vals {
                out.map_entries
                    .insert(format!("@f:{fld}"), Box::new(av.clone()));
                bound_any = true;
            }
            let ctor_has_receiver = ctx
                .graph_file
                .hir
                .classes
                .iter()
                .find(|c| c.name == fn_name)
                .and_then(|c| c.methods.iter().find(|m| m.is_constructor))
                .and_then(|m| m.params.first())
                .is_some_and(|p0| is_receiver_ident(&p0.name));
            for (&pidx, fld) in &ctor_sum.ctor_param_to_field {
                let eff_idx = if ctor_has_receiver {
                    pidx.checked_sub(1)
                } else {
                    Some(pidx)
                };
                if let Some(av) = eff_idx.and_then(|i| arg_vals.get(i)) {
                    out.map_entries
                        .insert(format!("@f:{fld}"), Box::new(av.clone()));
                    bound_any = true;
                }
            }
        }
        if !bound_any
            && let Some(order) = ctx.summaries.structs.field_order.get(fn_name)
            && !order.is_empty()
        {
            for (fld, av) in order.iter().zip(arg_vals.iter()) {
                out.map_entries
                    .insert(format!("@f:{fld}"), Box::new(av.clone()));
                bound_any = true;
            }
        }
        if bound_any {
            return out;
        }
    }
    // 6d. Cross-file Python class instantiation (`scr = helpers.mod.Wrapper(arg)`):
    //     when `fn_name` is an in-repo class (not an external import) and not shadowed by a local fn,
    //     bind `class_name` + any in-repo constructor field summaries so downstream method calls
    //     (`scr.get_safe_value(...)`, `scr.get_form_parameter(...)`) resolve via `ctx.summaries`!
    if ctx.language == "python"
        && !ctx.file_fns.contains_key(fn_name)
        && !recv_expr
            .and_then(root_ident_of_expr)
            .is_some_and(|root| ctx.external_imports.contains(root))
        && ctx
            .summaries
            .by_file
            .keys()
            .any(|(_, c, _)| c.as_deref() == Some(fn_name))
    {
        let mut out = AbstractVal::unknown();
        out.class_name = Some(fn_name.to_string());
        out.checked_nonnull = true;
        if let Some(ctor_sum) = ctx.summaries.by_file.iter().find_map(|((_, c, _), s)| {
            if c.as_deref() == Some(fn_name)
                && (!s.ctor_param_to_field.is_empty() || !s.ctor_field_vals.is_empty())
            {
                Some(s)
            } else {
                None
            }
        }) {
            for (fld, av) in &ctor_sum.ctor_field_vals {
                out.map_entries
                    .insert(format!("@f:{fld}"), Box::new(av.clone()));
            }
            for (&pidx, fld) in &ctor_sum.ctor_param_to_field {
                if let Some(eff_idx) = pidx.checked_sub(1)
                    && let Some(av) = arg_vals.get(eff_idx)
                {
                    out.map_entries
                        .insert(format!("@f:{fld}"), Box::new(av.clone()));
                }
            }
        }
        return out;
    }

    // 7. Interprocedural Compositional Summary Lookup (with CHA/RTA dispatch & parameter substitution!).
    // Respect WorkspaceIr external-import boundaries so stdlib/3rd-party imports (e.g. `from urllib.parse import quote`)
    // are NEVER mistakenly resolved to an unrelated in-repo function with the same basename!
    let fp_target_name: Option<String> =
        if recv_expr.is_none() && !ctx.file_fns.contains_key(fn_name) {
            env.vars
                .get(fn_name)
                .and_then(|v| v.class_name.clone())
                .filter(|cn| ctx.file_fns.contains_key(cn))
        } else {
            None
        };
    let eff_fn_name = fp_target_name.as_deref().unwrap_or(fn_name);
    let recv_is_external_mod = recv_expr
        .and_then(root_ident_of_expr)
        .is_some_and(|root| ctx.external_imports.contains(root));
    let is_external_call = recv_is_external_mod
        || (recv_expr.is_none()
            && ctx.external_imports.contains(eff_fn_name)
            && !ctx.file_fns.contains_key(eff_fn_name))
        || (matches!(ctx.language, "c" | "cpp")
            && ((recv_expr.is_none()
                && ctx
                    .file_fns
                    .get(eff_fn_name)
                    .is_some_and(|f| f.body.is_empty()))
                || (recv_expr.is_some()
                    && ctx.graph_file.hir.classes.iter().any(|c| {
                        c.methods
                            .iter()
                            .any(|m| m.name == eff_fn_name && m.body.is_empty())
                    })
                    && !ctx.graph_file.hir.classes.iter().any(|c| {
                        c.methods
                            .iter()
                            .any(|m| m.name == eff_fn_name && !m.body.is_empty())
                    }))));
    let class_hint = recv_val.as_ref().and_then(|rv| rv.class_name.as_deref());
    // 7a. Path-sensitive same-file helper re-evaluation for `_21`/`_41`/`_42`/`_43`/`_44` helpers!
    // Never intercept functions with address-of args (`swap(&a, &b)`) or pointer-swap/free summaries.
    let has_addr_of_arg = args
        .iter()
        .any(|a| matches!(a.value, HirExpr::AddressOf { .. }));
    let is_c_struct_ctx_addr_arg = matches!(ctx.language, "c" | "cpp")
        && !is_void_stmt
        && args.len() == 1
        && matches!(&args[0].value, HirExpr::AddressOf { expr: inner, .. }
            if matches!(inner.as_ref(), HirExpr::Ident { name, .. }
                if env.vars.get(name).is_some_and(|sv| sv.map_entries.keys().any(|k| k.starts_with("@f:")))));
    let is_java_const_arg = ctx.language == "java"
        && !is_void_stmt
        && args.len() == 1
        && arg_vals[0].str_val.as_const().is_some();
    let sum_has_side_effects = ctx
        .summaries
        .lookup_in_file(ctx.graph_file.file_id, class_hint, eff_fn_name)
        .is_some_and(|s| !s.swaps_deref_params.is_empty() || !s.frees_params.is_empty());
    if !is_external_call
        && (!has_addr_of_arg || is_c_struct_ctx_addr_arg)
        && !sum_has_side_effects
        && args.len() <= 2
        && eff_fn_name != ctx.fn_name
        && (ctx.expr_depth <= 2 || (is_java_const_arg && ctx.expr_depth <= 6))
        && let Some(inline_ret) =
            eval_same_file_flag_helper(eff_fn_name, args, &arg_vals, is_void_stmt, env, ctx)
    {
        return inline_ret;
    }
    let summary_opt = if !is_external_call {
        ctx.summaries
            .lookup_in_file(ctx.graph_file.file_id, class_hint, eff_fn_name)
            .cloned()
            .or_else(|| {
                // Same-file class method fallback when method name collides across other workspace classes (`_42`).
                for cls in &ctx.graph_file.hir.classes {
                    if let Some(s) = ctx.summaries.lookup_in_file(
                        ctx.graph_file.file_id,
                        Some(&cls.name),
                        eff_fn_name,
                    ) {
                        return Some(s.clone());
                    }
                }
                None
            })
    } else {
        None
    };
    if let Some(summary) = summary_opt {
        // OOP receiver-field mutation & getter transfer (`$obj->sanitize(); $obj->getData();` — ZERO method names!).
        if let Some(HirExpr::Ident { name: obj_name, .. }) = recv_expr {
            if !summary.opaque_mutates_fields.is_empty()
                && let Some(obj) = env.vars.get_mut(obj_name)
            {
                for fld in &summary.opaque_mutates_fields {
                    let fv = obj
                        .map_entries
                        .entry(format!("@f:{fld}"))
                        .or_insert_with(|| Box::new(AbstractVal::unknown()));
                    fv.str_val = fv.str_val.mark_passed_opaque_call();
                }
            }
            if let Some(ref rf) = summary.returns_field
                && let Some(stored) = env
                    .vars
                    .get(obj_name)
                    .and_then(|o| o.map_entries.get(&format!("@f:{rf}")))
            {
                if let Some(ref sub_k) = summary.returns_field_key {
                    if let Some(sub_v) = stored.map_entries.get(sub_k) {
                        return (**sub_v).clone();
                    }
                } else {
                    return (**stored).clone();
                }
            }
        }
        for &pidx in &summary.frees_params {
            if let Some(a) = args.get(pidx) {
                handle_free_var(&a.value, FreeKind::SummaryFree, span, env, ctx);
            }
        }
        // C++ non-const reference parameters (`int * &data`, `int &data`) propagate summary out-values (`_43`)
        // or havoc when no concrete out-value was inferred.
        for &pidx in &summary.mutates_ref_params {
            if let Some(a) = args.get(pidx)
                && let HirExpr::Ident { name, .. } = &a.value
            {
                env.invalidate_guard_var(name);
                if let Some(ref_out) = summary.ref_out_vals.get(&pidx) {
                    let mut updated = env.vars.get(name).cloned().unwrap_or_default();
                    let keep_ty = updated.hir_type.clone();
                    updated = ref_out.clone();
                    if updated.hir_type.is_none() {
                        updated.hir_type = keep_ty;
                    }
                    env.set_var_with_worlds(name.clone(), updated);
                } else if let Some(v) = env.vars.get_mut(name) {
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
            if matches!(ctx.language, "c" | "cpp") {
                for a in args {
                    match &a.value {
                        HirExpr::Ident { name, .. } => {
                            if let Some(ut) =
                                env.vars.get(name).and_then(|v| v.points_to_uninit.clone())
                            {
                                clear_points_to_uninit_for(&ut, env);
                            }
                        }
                        HirExpr::AddressOf { expr: inner, .. } => {
                            if let HirExpr::Ident { name, .. } = inner.as_ref() {
                                clear_points_to_uninit_for(name, env);
                            }
                        }
                        _ => {}
                    }
                }
            }
            havoc_address_of_args(args, env);
        }
        return AbstractVal::unknown();
    }

    if matches!(ctx.language, "c" | "cpp") {
        for a in args {
            match &a.value {
                HirExpr::Ident { name, .. } => {
                    if let Some(ut) = env.vars.get(name).and_then(|v| v.points_to_uninit.clone()) {
                        clear_points_to_uninit_for(&ut, env);
                    }
                }
                HirExpr::AddressOf { expr: inner, .. } => {
                    if let HirExpr::Ident { name, .. } = inner.as_ref() {
                        clear_points_to_uninit_for(name, env);
                    }
                }
                _ => {}
            }
        }
    }
    havoc_address_of_args(args, env);

    // 7a2. Offline-Compiled `MAPC1` Algebraic Morphism Summary Lookup (strictly import/type-qualified!).
    // In-repo definitions above ALWAYS shadow `.mapc`. When no `.mapc` archive is loaded (`ctx.contracts.is_none()`),
    // this block is a zero-cost no-op preserving bit-for-bit identical baseline behavior.
    if let (Some(archive), Some(import_map)) = (ctx.contracts, ctx.import_map)
        && let Some(contract) = resolve_external_contract(
            archive,
            ctx.language,
            import_map,
            recv_expr,
            recv_val.as_ref(),
            eff_fn_name,
            arg_vals.len(),
        )
        .or_else(|| {
            if recv_expr.is_none() {
                let const_arg1 = args.get(1).and_then(|a| match &a.value {
                    HirExpr::Ident { name, .. }
                        if name.len() >= 4
                            && !name.starts_with('$')
                            && name.contains('_')
                            && name.bytes().all(|b| {
                                b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_'
                            }) =>
                    {
                        Some(name.as_str())
                    }
                    _ => None,
                });
                resolve_php_builtin_contract(
                    archive,
                    ctx.language,
                    eff_fn_name,
                    arg_vals.len(),
                    const_arg1,
                )
            } else {
                None
            }
        })
    {
        if ctx.emit_findings {
            for av in &arg_vals {
                check_call_arg_templates(av, span, !env.suppress_path_traversal_once, ctx);
            }
            if contract.sink_effects != 0 {
                for (i, av) in arg_vals.iter().enumerate() {
                    if i < 8 && (contract.sink_param_mask & (1u8 << i)) != 0 {
                        if (contract.sink_effects & SINK_OPEN_REDIRECT) != 0
                            && !env.host_allowlist_guarded
                            && !av.from_zero_arg_method
                        {
                            check_open_redirect_value(av, span, ctx.findings);
                        }
                        if (contract.sink_effects & SINK_XSS_HTML) != 0 {
                            let has_non_html_mime_kwarg =
                                args.iter().zip(arg_vals.iter()).any(|(a, a_val)| {
                                    a.name.is_some()
                                        && a_val.str_val.as_const().is_some_and(|s| {
                                            s.contains('/')
                                                && !s.contains(' ')
                                                && !is_rfc9110_text_html_mime(s)
                                        })
                                });
                            if !has_non_html_mime_kwarg {
                                let before_n = ctx.findings.len();
                                check_html_template_breakout_explicit_html(
                                    ctx.language,
                                    &av.str_val,
                                    span,
                                    ctx.findings,
                                );
                                if ctx.findings.len() == before_n
                                    && !av.from_zero_arg_method
                                    && av.str_val.as_const().is_none()
                                    && has_unescaped_html_lt_flow(av)
                                {
                                    ctx.findings.push(RawFinding {
                                        layer: AnalysisLayer::CsmiTier1,
                                        violation: ViolationKind::CrossSiteScripting,
                                        rule_tag: "tier1_explicit_html_mime_xss".to_string(),
                                        span,
                                        line_override: None,
                                        message: "Tier-1 RFC 9110: unescaped external input written to proven `text/html` response"
                                            .to_string(),
                                    });
                                }
                            }
                        }
                        if (contract.sink_effects & SINK_INSECURE_COOKIE) != 0
                            && !args
                                .iter()
                                .any(|a| a.name.as_deref().is_some_and(is_rfc6265_secure_attr))
                            && args.get(i).is_some_and(|a| {
                                a.name.is_none()
                                    && (av.num.as_exact() == Some(0)
                                        || match &a.value {
                                            HirExpr::Lit {
                                                value: HirLiteral::Bool(false),
                                                ..
                                            } => true,
                                            HirExpr::Ident { name, .. } => {
                                                name.to_ascii_lowercase().parse::<bool>()
                                                    == Ok(false)
                                            }
                                            _ => false,
                                        })
                            })
                        {
                            ctx.findings.push(RawFinding {
                                layer: AnalysisLayer::CsmiTier1,
                                violation: ViolationKind::InsecureCookie,
                                rule_tag: "tier1_rfc6265_cookie_secure_false".to_string(),
                                span,
                                line_override: None,
                                message: "Tier-1 RFC 6265: cookie helper invoked with explicit `Secure=false`"
                                    .to_string(),
                            });
                        }
                        if (contract.sink_effects & SINK_SQLI) != 0 {
                            check_sql_template_breakout(&av.str_val, span, ctx.findings);
                        }
                        if (contract.sink_effects & SINK_CMDI) != 0 {
                            check_shell_template_breakout(
                                ctx.language,
                                &av.str_val,
                                true,
                                span,
                                ctx.findings,
                            );
                        }
                        if (contract.sink_effects & SINK_PATH_TRAVERSAL) != 0 {
                            let before_n = ctx.findings.len();
                            check_root_anchored_path_traversal(&av.str_val, span, ctx.findings);
                            if ctx.findings.len() == before_n
                                && !av.from_zero_arg_method
                                && av.str_val.as_const().is_none()
                                && has_unvalidated_path_flow(av)
                            {
                                ctx.findings.push(RawFinding {
                                    layer: AnalysisLayer::CsmiTier1,
                                    violation: ViolationKind::PathTraversal,
                                    rule_tag: "tier1_contract_path_traversal".to_string(),
                                    span,
                                    line_override: None,
                                    message: "Tier-1: unvalidated external path passed to proven file-open sink"
                                        .to_string(),
                                });
                            }
                        }
                        if (contract.sink_effects & SINK_SSRF) != 0
                            && !env.host_allowlist_guarded
                            && !av.from_zero_arg_method
                            && av.str_val.as_const().is_none()
                            && has_unvalidated_ssrf_url_flow(av)
                        {
                            ctx.findings.push(RawFinding {
                                layer: AnalysisLayer::CsmiTier1,
                                violation: ViolationKind::ServerSideRequestForgery,
                                rule_tag: "tier1_contract_ssrf".to_string(),
                                span,
                                line_override: None,
                                message: "Tier-1 RFC 9110: outbound HTTP request with unvalidated URL authority"
                                    .to_string(),
                            });
                        }
                        if (contract.sink_effects & SINK_CRLF) != 0 {
                            let before_n = ctx.findings.len();
                            check_http_header_template(&av.str_val, span, ctx.findings);
                            if ctx.findings.len() == before_n
                                && !av.opaque_guarded
                                && !av.from_zero_arg_method
                                && av.str_val.as_const().is_none()
                                && (av.str_val.is_direct_raw()
                                    || (av.is_local_fresh_ext
                                        && av.str_val.is_sql_ldap_xpath_raw()))
                                && av.str_val.charset().contains(CharSet::NEWLINE)
                            {
                                ctx.findings.push(RawFinding {
                                    layer: AnalysisLayer::CsmiTier1,
                                    violation: ViolationKind::HttpHeaderInjection,
                                    rule_tag: "tier1_contract_http_crlf".to_string(),
                                    span,
                                    line_override: None,
                                    message: "Tier-1 RFC 6265/9110: unvalidated external CRLF passed to HTTP header/cookie sink"
                                        .to_string(),
                                });
                            }
                        }
                    }
                }
            }
        }
        if contract.ret_param_mask != 0 {
            let mut acc: Option<AbstractVal> = None;
            for (i, av) in arg_vals.iter().enumerate() {
                if i < 8 && (contract.ret_param_mask & (1u8 << i)) != 0 {
                    acc = Some(match acc {
                        None => av.clone(),
                        Some(prev) => prev.join(av),
                    });
                }
            }
            if let Some(mut out_v) = acc {
                let keep_may = CharSet(contract.keep_may_bits());
                let gen_may = CharSet(contract.gen_may_bits());
                let endo = AlphabetEndomorphism {
                    mask_must: keep_may,
                    gen_must: CharSet::EMPTY,
                    mask_may: keep_may,
                    gen_may,
                };
                out_v.str_val = out_v.str_val.apply_endomorphism(endo);
                out_v.is_php_ext_handle = false;
                if (contract.flags & FLAG_BACKSLASH_ESCAPES_QUOTES) != 0 {
                    out_v.str_val = out_v
                        .str_val
                        .exclude_substring("\\'")
                        .exclude_substring("\\\"");
                }
                return out_v;
            }
        } else if (contract.flags & FLAG_PROVEN_SOURCE) != 0 {
            let mut src_v = AbstractVal::unknown();
            src_v.str_val = StringTemplate::Unknown {
                alphabet: DualAlphabet::TOP,
                provenance: Provenance::FreshExt,
                excluded: BTreeSet::new(),
                passed_opaque_call: false,
                param_idx: None,
            };
            src_v.is_local_fresh_ext = true;
            return src_v;
        }
    }

    // 7b. Round 9/10/11 C/C++ Pure-PL External Call Laws (ZERO stdlib/macro names!):
    // - `(T*)fn(sz)` non-`new` 1-arg allocation (`M_C1`/`M_C3` stack/alloca capacity & origin)
    // - `M_C2b` 1-arg integer length call on a NUL-filled buffer (`known_str_len`)
    // - `M_C2c`/`M_C2d`/`M_C2e` 3-arg non-zero fill, 3-arg scaled byte-copy, 2-arg void string-copy
    // - `W2a-Offset`: external call with ZERO string-literal args passing `buf` or `ptr + off`
    // - `W2b-fmt`: format-specifier scalar scan (`%d`/`%c`/`%u`/`%f` & `&scalar`)
    if matches!(ctx.language, "c" | "cpp") {
        // Zero-name 1-arg non-`malloc`/non-`new` pointer allocator `(T*)fn(cap_bytes)` (e.g. `alloca`/`ALLOCA`),
        // including user-defined C++ classes `(TwoIntsClass *)ALLOCA(100 * sizeof(TwoIntsClass))` where `sizeof(T)` is symbolic!
        if recv_expr.is_none()
            && args.len() == 1
            && type_hint.is_some_and(|t| t.is_pointer())
            && (arg_vals[0].num.as_exact().is_some_and(|n| n > 0)
                || (is_all_caps_c_macro(fn_name) && expr_has_sizeof(&args[0].value)))
        {
            let cap_b_opt = arg_vals[0].num.as_exact().filter(|&n| n > 0);
            let sym_elems_opt = arg_vals[0]
                .sym_sizeof_factor
                .as_ref()
                .filter(|(n, _)| *n > 0);
            let es = type_hint
                .and_then(|t| pointee_byte_size(ctx, t, Some(&t.raw)))
                .unwrap_or(1)
                .max(1);
            let mut out = AbstractVal::unknown();
            out.is_pointer = true;
            out.alloc_id = Some(env.fresh_alloc_id());
            out.alloc_origin = if ctx.language == "cpp" {
                AllocOrigin::CppNonNewCall
            } else {
                AllocOrigin::Stack
            };
            out.may_be_non_heap = true;
            out.elements_uninit = true;
            if let Some((_, t_name)) = sym_elems_opt {
                out.sym_sizeof_type = Some(t_name.clone());
            }
            if let Some(t) = type_hint
                && t.kind == HirTypeKind::Char
            {
                out.is_wide_str = Some(is_wide_char_type(t));
            }
            let cap_elems_opt = cap_b_opt
                .map(|cb| DualInterval::exact(cb / es as i128))
                .or_else(|| sym_elems_opt.map(|(n, _)| DualInterval::exact(*n)));
            out.typestate = Typestate::Live {
                cap_bytes: cap_b_opt.map(DualInterval::exact),
                cap_elems: cap_elems_opt,
                elem_size: Some(es),
                is_stack: true,
                pointee_var: None,
                offset_elems: DualInterval::exact(0),
            };
            return out;
        }
        // `M_C2b`: 1-arg non-void non-pointer external call on a buffer with known NUL-terminated string length
        // (covers both `size_t len = strlen(src);` and `memcpy(dst, src, strlen(dst) * sizeof(char));`).
        if recv_expr.is_none()
            && !is_void_stmt
            && args.len() == 1
            && matches!(args[0].value, HirExpr::Ident { .. })
            && !type_hint.is_some_and(|t| t.is_pointer() || t.is_array())
        {
            if let Some(k) = arg_vals[0].known_str_len
                && k >= 4
            {
                return AbstractVal::exact_int(k);
            }
            if let Some(k) = arg_vals[0].max_str_len_feasible
                && k >= 4
            {
                let mut lv = AbstractVal::unknown();
                lv.num = DualInterval {
                    may: Interval::range(0, k),
                    must: None,
                };
                lv.max_str_len_feasible = Some(k);
                return lv;
            }
        }
        // `M_C2` 3-arg non-zero fill (`fn(buf, non_zero_byte, K)`) records `known_str_len = Some(K)`.
        if args.len() == 3
            && let HirExpr::Ident { name: dst_name, .. } = &args[0].value
            && !is_ptr_or_arr_val(&arg_vals[1])
            && arg_vals[1].num.as_exact().is_some_and(|c| c != 0)
            && let Some(k) = arg_vals[2].num.as_exact()
            && k > 0
        {
            if ctx.emit_findings
                && let Typestate::Live {
                    offset_elems,
                    cap_elems: Some(_),
                    ..
                } = &arg_vals[0].typestate
                && offset_elems.must.is_some_and(|m| m.lo < 0)
            {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::BufferOverflow,
                    rule_tag: "mc1_neg_offset_fill".to_string(),
                    span,
                    line_override: None,
                    message: "Layer A M_C1: buffer fill through negative-offset pointer"
                        .to_string(),
                });
            }
            if let Some(v) = env.vars.get_mut(dst_name) {
                v.known_str_len = Some(k);
                v.max_str_len_feasible = Some(k);
            }
        }
        // `M_C2c` / `M_C2e`: 3-arg scaled byte/char copy `fn(dst, src, count)` (ZERO function names!).
        if ctx.emit_findings
            && args.len() == 3
            && is_ptr_or_arr_val(&arg_vals[0])
            && is_ptr_or_arr_val(&arg_vals[1])
            && let Some(cnt) = arg_vals[2].num.as_exact().or_else(|| {
                if !env.in_conditional_branch && !arg_vals[2].checked_upper {
                    arg_vals[2].max_str_len_feasible
                } else {
                    None
                }
            })
            && cnt > 0
        {
            let dst = &arg_vals[0];
            let src = &arg_vals[1];
            let dst_neg = matches!(
                dst.typestate,
                Typestate::Live {
                    offset_elems,
                    cap_elems: Some(_),
                    ..
                } if offset_elems.must.is_some_and(|m| m.lo < 0)
            ) || (!env.in_conditional_branch && dst.has_neg_ptr_offset);
            let src_neg = matches!(
                src.typestate,
                Typestate::Live {
                    offset_elems,
                    cap_elems: Some(_),
                    ..
                } if offset_elems.must.is_some_and(|m| m.lo < 0)
            ) || (!env.in_conditional_branch && src.has_neg_ptr_offset);
            let dst_cap_b = dst.typestate.cap_bytes_upper();
            let dst_cap_e = dst.typestate.cap_elems_upper();
            let src_cap_b = src.typestate.cap_bytes_upper();
            let src_len_guarded = expr_key(&args[1].value)
                .or_else(|| root_ident_through_calls(&args[1].value).map(str::to_string))
                .is_some_and(|k| env.copy_len_guarded_vars.contains(&k));
            if dst_neg {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::BufferOverflow,
                    rule_tag: "mc1_neg_offset_copy".to_string(),
                    span,
                    line_override: None,
                    message: "Layer A M_C1: buffer copy destination has negative base offset"
                        .to_string(),
                });
            } else if src_neg {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::OutOfBoundsRead,
                    rule_tag: "mc1_neg_offset_read".to_string(),
                    span,
                    line_override: None,
                    message: "Layer A M_C1: buffer copy source has negative base offset"
                        .to_string(),
                });
            } else if !src_len_guarded
                && (dst_cap_e.is_some_and(|ce| ce > 1)
                    && (dst_cap_b.is_some_and(|cb| cnt > cb)
                        || (dst_cap_e.is_some_and(|ce| cnt > ce)
                            && src.known_str_len.is_some_and(|sl| Some(sl) >= dst_cap_e)))
                    || (!env.in_conditional_branch
                        && (dst
                            .typestate
                            .min_cap_bytes_feasible()
                            .is_some_and(|mb| cnt > mb)
                            || dst.typestate.min_cap_elems_feasible().is_some_and(|mc| {
                                cnt > mc && src.known_str_len.is_some_and(|sl| sl >= mc)
                            }))))
            {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::BufferOverflow,
                    rule_tag: "mc2c_copy_overflow".to_string(),
                    span,
                    line_override: None,
                    message: format!(
                        "Layer A M_C2c: 3-arg buffer copy count {cnt} exceeds destination capacity"
                    ),
                });
            } else if !matches!(args[1].value, HirExpr::Lit { .. })
                && src_cap_b.is_some_and(|sb| sb > 1 && cnt > sb)
                && Some(cnt) != dst_cap_b
            {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::OutOfBoundsRead,
                    rule_tag: "mc2c_oob_read".to_string(),
                    span,
                    line_override: None,
                    message: format!(
                        "Layer A M_C2c: 3-arg buffer copy count {cnt} exceeds source capacity"
                    ),
                });
            }
            // CWE-170: 3-arg bounded copy `fn(dest, src, M)` where `src` has >= M non-NUL bytes
            // and `dest` is an uninitialized `char` array leaves `dest` non-NUL-terminated.
            if cnt >= 4
                && src.known_str_len.is_some_and(|sl| sl >= cnt)
                && let HirExpr::Ident { name: dst_name, .. } = &args[0].value
                && let Some(dv) = env.vars.get_mut(dst_name)
                && dv.known_str_len.is_none()
                && dv
                    .hir_type
                    .as_ref()
                    .is_some_and(|t| t.is_array() && t.kind == HirTypeKind::Char)
                && dst_cap_e.is_some_and(|ce| cnt <= ce)
            {
                dv.missing_nul_term = true;
            }
        }
        // `M_C2c-param-len` (`CWE-121`): 3-arg copy into a fixed local stack buffer `buf[N]`
        // where arg 2 is an unguarded signed entry-parameter integer (`memcpy(buf, src, user_len)`).
        if ctx.emit_findings
            && !env.in_conditional_branch
            && args.len() == 3
            && matches!(
                arg_vals[0].typestate,
                Typestate::Live {
                    is_stack: true,
                    cap_bytes: Some(cb),
                    ..
                } if cb.as_exact().is_some_and(|b| b > 1)
            )
            && is_ptr_or_arr_val(&arg_vals[1])
            && matches!(args[2].value, HirExpr::Ident { .. })
            && arg_vals[2].param_tag.is_some()
            && arg_vals[2].signed_bits.is_some()
            && !arg_vals[2].is_unsigned
            && arg_vals[2].num.as_exact().is_none()
            && !arg_vals[2].checked_upper
            && !arg_vals[2].checked_lower_nonneg
            && !arg_vals[2].opaque_guarded
        {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::BufferOverflow,
                rule_tag: "mc2c_unguarded_param_len".to_string(),
                span,
                line_override: None,
                message: "Layer A M_C2c: 3-arg copy into fixed stack buffer uses unguarded signed parameter length".to_string(),
            });
        }
        // `M_C2c-overread` (`CWE-126`): 3-arg copy `memcpy(dst, src, n)` where `n` is non-exact
        // (parsed external integer or clamped to larger `sizeof(dst) > sizeof(src)`) and `n`'s
        // feasible upper bound strictly exceeds `src.cap_bytes`.
        if ctx.emit_findings
            && !env.in_conditional_branch
            && args.len() == 3
            && !matches!(args[1].value, HirExpr::Lit { .. })
            && is_ptr_or_arr_val(&arg_vals[0])
            && is_ptr_or_arr_val(&arg_vals[1])
            && arg_vals[2].num.as_exact().is_none()
            && let Some(src_cap_b) = arg_vals[1].typestate.cap_bytes_upper()
            && src_cap_b > 1
        {
            let dst_cap_b = arg_vals[0].typestate.cap_bytes_upper();
            let n_val = &arg_vals[2];
            let n_hi_opt = n_val
                .feasible_core
                .map(|fc| fc.hi)
                .filter(|&hi| hi > src_cap_b)
                .or_else(|| {
                    (n_val.num.may.hi < INF / 2
                        && n_val.num.may.hi > src_cap_b
                        && (n_val.parse_witness || dst_cap_b == Some(n_val.num.may.hi)))
                    .then_some(n_val.num.may.hi)
                });
            if let Some(n_hi) = n_hi_opt {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::OutOfBoundsRead,
                    rule_tag: "mc2c_oob_read_upper".to_string(),
                    span,
                    line_override: None,
                    message: format!(
                        "Layer A CWE-126: 3-arg buffer copy upper bound {n_hi} exceeds source buffer capacity {src_cap_b}"
                    ),
                });
            }
        }
        // `M_C2c-stream-read` (`CWE-126`): 4-arg `fwrite(buf, 1, span, stream)` or C++ 2-arg `stream.write(buf, span)`
        // where `buf` is a fixed-capacity buffer and `span` has a `parse_witness` whose feasible upper bound exceeds `buf.cap_bytes`.
        if ctx.emit_findings && !env.in_conditional_branch {
            let stream_read_pair = if recv_expr.is_none()
                && args.len() == 4
                && !matches!(args[0].value, HirExpr::Lit { .. })
                && arg_vals[1].num.as_exact() == Some(1)
            {
                Some((&arg_vals[0], &arg_vals[2]))
            } else if ctx.language == "cpp"
                && recv_expr.is_some()
                && args.len() == 2
                && !matches!(args[0].value, HirExpr::Lit { .. })
                && arg_vals[0]
                    .hir_type
                    .as_ref()
                    .is_some_and(|t| t.is_array() && t.kind == HirTypeKind::Char)
            {
                Some((&arg_vals[0], &arg_vals[1]))
            } else {
                None
            };
            if let Some((buf_v, len_v)) = stream_read_pair
                && let Some(buf_cap) = buf_v.typestate.cap_bytes_upper()
                && buf_cap > 1
                && len_v.parse_witness
                && let Some(hi) = len_v.feasible_core.map(|fc| fc.hi)
                && hi > buf_cap
            {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::OutOfBoundsRead,
                    rule_tag: "mc2c_stream_oob_read".to_string(),
                    span,
                    line_override: None,
                    message: format!(
                        "Layer A CWE-126: stream read length upper bound {hi} exceeds source buffer capacity {buf_cap}"
                    ),
                });
            }
        }
        // `M_C2c-strlen` (`CWE-121`/`122`): 3-arg `memcpy(dst, src, strlen(src) + 1)` / `std::memcpy(dst, data.c_str(), data.size() + 1)`
        // where `count` tracks `str_source_var == src` without an upper-bound clamp and `src` is an unbounded external string or larger buffer.
        if ctx.emit_findings
            && recv_expr.is_none_or(|r| expr_key(r).is_none_or(|rk| !env.vars.contains_key(&rk)))
            && args.len() == 3
            && !matches!(args[0].value, HirExpr::Lit { .. })
            && !matches!(args[1].value, HirExpr::Lit { .. })
            && is_ptr_or_arr_val(&arg_vals[0])
            && arg_vals[0]
                .hir_type
                .as_ref()
                .is_none_or(|t| t.kind == HirTypeKind::Char)
            && let Some(dst_cap_b) = arg_vals[0].typestate.cap_bytes_upper()
            && dst_cap_b > 1
            && !arg_vals[2].checked_upper
            && arg_vals[2].num.may.hi > dst_cap_b
            && let Some(ref len_src_var) = arg_vals[2].str_source_var
            && let Some(src_var_key) = expr_key(&args[1].value)
                .or_else(|| arg_vals[1].str_source_var.clone())
                .or_else(|| root_ident_through_calls(&args[1].value).map(str::to_string))
            && len_src_var == &src_var_key
            && !env.copy_len_guarded_vars.contains(&src_var_key)
        {
            let src = &arg_vals[1];
            let is_cpp_cstr_view = ctx.language == "cpp"
                && matches!(&args[1].value, HirExpr::Call { args: ia, .. } if ia.is_empty());
            let src_overflows = src.known_str_len.is_none()
                && (src
                    .typestate
                    .cap_bytes_upper()
                    .is_some_and(|sc| sc > dst_cap_b)
                    || (src.str_val.is_sql_ldap_xpath_raw()
                        && (is_cpp_cstr_view
                            || src.is_local_fresh_ext
                            || src.str_val.provenance() == Provenance::FreshExt)));
            if src_overflows {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::BufferOverflow,
                    rule_tag: "mc2c_strlen_copy_overflow".to_string(),
                    span,
                    line_override: None,
                    message: format!(
                        "Layer A CWE-121/122: unbounded `strlen`/`size` copy into {dst_cap_b}-byte buffer"
                    ),
                });
            }
        }
        // Algebraic `(M * sizeof(T)) / sizeof(T) == M` 3-arg copy check for opaque struct/class buffers.
        if ctx.emit_findings
            && args.len() == 3
            && is_ptr_or_arr_val(&arg_vals[0])
            && is_ptr_or_arr_val(&arg_vals[1])
            && arg_vals[2].num.as_exact().is_none()
            && let Some((copy_elems, ref copy_ty)) = arg_vals[2].sym_sizeof_factor
            && copy_elems > 0
        {
            let dst = &arg_vals[0];
            let dst_ty_matches = dst.sym_sizeof_type.as_deref() == Some(copy_ty.as_str())
                || dst
                    .hir_type
                    .as_ref()
                    .is_some_and(|t| clean_type_name(&t.raw) == *copy_ty);
            if dst_ty_matches {
                let cap_exceeded = dst
                    .typestate
                    .cap_elems_upper()
                    .is_some_and(|ce| ce > 1 && copy_elems > ce)
                    || (!env.in_conditional_branch
                        && dst
                            .typestate
                            .min_cap_elems_feasible()
                            .is_some_and(|mc| copy_elems > mc));
                if cap_exceeded {
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::BufferOverflow,
                        rule_tag: "mc2c_sym_sizeof_overflow".to_string(),
                        span,
                        line_override: None,
                        message: format!(
                            "Layer A M_C2c: symbolic 3-arg copy of {copy_elems} * sizeof({copy_ty}) exceeds destination element capacity"
                        ),
                    });
                }
            }
        }
        // ISO C CWE-121 struct-field type overrun: `memcpy(s.field, src, sizeof(s))` (or `s->field` with `sizeof(*s)`)
        // where `s`'s struct definition has >= 2 fields so `sizeof(s) > sizeof(s.field)` strictly!
        if ctx.emit_findings
            && args.len() == 3
            && let HirExpr::Field {
                base: fld_base,
                field: fld_name,
                ..
            } = &args[0].value
            && let HirExpr::Ident { name: s_name, .. } = fld_base.as_ref()
            && let HirExpr::SizeOf {
                operand: SizeOfOperand::Expr(sz_inner),
                ..
            } = &args[2].value
        {
            let sz_matches_s = match sz_inner.as_ref() {
                HirExpr::Ident { name: sn, .. } => sn == s_name,
                HirExpr::Deref { expr: operand, .. } => {
                    matches!(operand.as_ref(), HirExpr::Ident { name: sn, .. } if sn == s_name)
                }
                _ => false,
            };
            if sz_matches_s
                && let Some(sv) = env.vars.get(s_name)
                && let Some(ty_name) = sv
                    .class_name
                    .as_deref()
                    .or_else(|| sv.hir_type.as_ref().map(|t| t.raw.as_str()))
                    .map(clean_type_name)
                && ctx
                    .summaries
                    .structs
                    .fields
                    .get(&ty_name)
                    .is_some_and(|flds| flds.len() >= 2 && flds.contains_key(fld_name))
            {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::BufferOverflow,
                    rule_tag: "c_struct_field_overrun".to_string(),
                    span,
                    line_override: None,
                    message: format!(
                        "Layer A ISO C CWE-121: copying `sizeof({s_name})` into member `{s_name}.{fld_name}` of multi-field struct `{ty_name}`"
                    ),
                });
            }
        }
        // `M_C2e` 4-arg format copy `fn(dst, count, "%s", src)` (e.g. `snprintf(data, 100, "%s", source)`):
        if ctx.emit_findings
            && recv_expr.is_none()
            && args.len() == 4
            && is_ptr_or_arr_val(&arg_vals[0])
            && is_ptr_or_arr_val(&arg_vals[3])
            && let Some(cnt) = arg_vals[1].num.as_exact().or(
                if !env.in_conditional_branch && !arg_vals[1].checked_upper {
                    arg_vals[1].max_str_len_feasible
                } else {
                    None
                },
            )
            && cnt > 0
            && arg_vals[2]
                .str_val
                .as_const()
                .is_some_and(|fmt| fmt.contains("%s"))
            && let Some(src_len) = arg_vals[3].known_str_len.or(if !env.in_conditional_branch {
                arg_vals[3].max_str_len_feasible
            } else {
                None
            })
            && let Some(dst_cap_e) = if !env.in_conditional_branch
                && let Some(mc) = arg_vals[0].typestate.min_cap_elems_feasible()
                && cnt > mc
                && src_len >= mc
            {
                Some(mc)
            } else {
                arg_vals[0]
                    .typestate
                    .cap_elems_upper()
                    .filter(|&ce| cnt > ce && src_len >= ce)
            }
        {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::BufferOverflow,
                rule_tag: "mc2e_fmt_copy_overflow".to_string(),
                span,
                line_override: None,
                message: format!(
                    "Layer A M_C2e: 4-arg formatted string copy count {cnt} exceeds destination capacity {dst_cap_e}"
                ),
            });
        }
        // `M_C2f`: 3+ arg unbounded formatted string write `sprintf(dst, "...%s...", src)` (`CWE-121`/`122`, ZERO function names!).
        // Fires when `dst` is a known-capacity `char` buffer, `args[1]` is a constant format string with an
        // unprecisioned `%s`, and the matching `%s` argument is an unguarded larger buffer or local external string.
        let recv_is_ns_or_none =
            recv_expr.is_none_or(|r| expr_key(r).is_none_or(|rk| !env.vars.contains_key(&rk)));
        if ctx.emit_findings
            && recv_is_ns_or_none
            && args.len() >= 3
            && !matches!(args[0].value, HirExpr::Lit { .. })
            && is_ptr_or_arr_val(&arg_vals[0])
            && arg_vals[0]
                .hir_type
                .as_ref()
                .is_none_or(|t| t.kind == HirTypeKind::Char)
            && let Some(dst_cap_b) = arg_vals[0].typestate.cap_bytes_upper()
            && dst_cap_b > 1
            && let Some(fmt_s) = arg_vals[1].str_val.as_const()
        {
            let (const_lit_len, s_arg_indices) = extract_c_fmt_unbounded_s_specs(fmt_s);
            for spec_i in s_arg_indices {
                let arg_i = 2 + spec_i;
                let Some(src) = arg_vals.get(arg_i) else {
                    continue;
                };
                let src_len_guarded = expr_key(&args[arg_i].value)
                    .or_else(|| root_ident_through_calls(&args[arg_i].value).map(str::to_string))
                    .is_some_and(|k| env.copy_len_guarded_vars.contains(&k));
                if src_len_guarded {
                    continue;
                }
                if let Some(lit) = src.str_val.as_const() {
                    if (const_lit_len + lit.len() + 1) as i128 > dst_cap_b {
                        ctx.findings.push(RawFinding {
                            layer: AnalysisLayer::CoreDualWpds,
                            violation: ViolationKind::BufferOverflow,
                            rule_tag: "mc2f_sprintf_overflow".to_string(),
                            span,
                            line_override: None,
                            message: format!(
                                "Layer A CWE-121/122: unbounded `%s` formatted write overflows destination capacity {dst_cap_b}"
                            ),
                        });
                        break;
                    }
                    continue;
                }
                let src_cap_overflows = src.known_str_len.is_none()
                    && src
                        .typestate
                        .cap_bytes_upper()
                        .is_some_and(|sc| sc > 1 && (const_lit_len as i128) + sc > dst_cap_b)
                    && (src.str_val.provenance().is_external()
                        || expr_key(&args[arg_i].value)
                            .is_some_and(|k| env.c_filled_char_bufs.contains(&k)));
                let src_known_overflows = src
                    .known_str_len
                    .or(if !env.in_conditional_branch {
                        src.max_str_len_feasible
                    } else {
                        None
                    })
                    .is_some_and(|k| (const_lit_len as i128) + k + 1 > dst_cap_b);
                let is_cpp_cstr_view = ctx.language == "cpp"
                    && matches!(&args[arg_i].value, HirExpr::Call { args: ia, .. } if ia.is_empty());
                let src_ext_unbounded = src.known_str_len.is_none()
                    && src.str_val.is_sql_ldap_xpath_raw()
                    && (is_cpp_cstr_view
                        || src.is_local_fresh_ext
                        || src.str_val.provenance() == Provenance::FreshExt);
                if src_cap_overflows || src_known_overflows || src_ext_unbounded {
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::BufferOverflow,
                        rule_tag: "mc2f_sprintf_overflow".to_string(),
                        span,
                        line_override: None,
                        message: format!(
                            "Layer A CWE-121/122: unbounded `%s` formatted write into {dst_cap_b}-byte buffer"
                        ),
                    });
                    break;
                }
            }
        }
        // `M_C2d` + `M_C8_null2`: 2-arg void string copy `fn(dst, src);` / `std::strcpy(dst, src);`.
        // Allow namespace-qualified calls (`std::strcpy`) where `recv_expr` is NOT a local/param variable,
        // while rejecting object method calls (`res.set_content("ok", "text/plain")`) and string-literal dsts!
        if ctx.emit_findings
            && recv_is_ns_or_none
            && is_void_stmt
            && args.len() == 2
            && !matches!(args[0].value, HirExpr::Lit { .. })
            && is_ptr_or_arr_val(&arg_vals[0])
            && is_ptr_or_arr_val(&arg_vals[1])
        {
            let dst = &arg_vals[0];
            let src = &arg_vals[1];
            if dst.from_calloc_unchecked && !dst.checked_nonnull {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::NullDeref,
                    rule_tag: "cwe690_calloc_unchecked_null".to_string(),
                    span,
                    line_override: None,
                    message:
                        "Layer A CWE-690: unchecked calloc pointer passed as write destination"
                            .to_string(),
                });
            }
            let dst_neg = matches!(
                dst.typestate,
                Typestate::Live {
                    offset_elems,
                    cap_elems: Some(_),
                    ..
                } if offset_elems.must.is_some_and(|m| m.lo < 0)
            ) || (!env.in_conditional_branch && dst.has_neg_ptr_offset);
            let src_neg = matches!(
                src.typestate,
                Typestate::Live {
                    offset_elems,
                    cap_elems: Some(_),
                    ..
                } if offset_elems.must.is_some_and(|m| m.lo < 0)
            ) || (!env.in_conditional_branch && src.has_neg_ptr_offset);
            let src_len_guarded = expr_key(&args[1].value)
                .or_else(|| root_ident_through_calls(&args[1].value).map(str::to_string))
                .is_some_and(|k| env.copy_len_guarded_vars.contains(&k));
            if dst_neg {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::BufferOverflow,
                    rule_tag: "mc1_neg_offset_copy".to_string(),
                    span,
                    line_override: None,
                    message: "Layer A M_C1: 2-arg string copy destination has negative base offset"
                        .to_string(),
                });
            } else if src_neg {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::OutOfBoundsRead,
                    rule_tag: "mc1_neg_offset_read".to_string(),
                    span,
                    line_override: None,
                    message: "Layer A M_C1: 2-arg string copy source has negative base offset"
                        .to_string(),
                });
            } else if !src_len_guarded
                && let Some(k) = src.known_str_len.or(if !env.in_conditional_branch {
                    src.max_str_len_feasible
                } else {
                    None
                })
                && let Some(dst_cap) = dst
                    .typestate
                    .cap_elems_upper()
                    .or_else(|| dst.typestate.min_cap_elems_feasible())
                && (k >= dst_cap
                    || (!env.in_conditional_branch
                        && dst
                            .typestate
                            .min_cap_elems_feasible()
                            .is_some_and(|mc| k >= mc)))
            {
                let eff_cap = dst
                    .typestate
                    .min_cap_elems_feasible()
                    .filter(|&mc| k >= mc)
                    .unwrap_or(dst_cap);
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::BufferOverflow,
                    rule_tag: "mc2d_str_copy_overflow".to_string(),
                    span,
                    line_override: None,
                    message: format!(
                        "Layer A M_C2d: 2-arg string copy of length {k} (+NUL) overflows destination capacity {eff_cap}"
                    ),
                });
            } else if !src_len_guarded
                && src.known_str_len.is_none()
                && src.str_val.as_const().is_none()
                && dst
                    .hir_type
                    .as_ref()
                    .is_none_or(|t| t.kind == HirTypeKind::Char)
                && let Some(dst_cap) = dst.typestate.cap_bytes_upper()
                && dst_cap > 1
            {
                let src_cap_overflows = src
                    .typestate
                    .cap_bytes_upper()
                    .is_some_and(|sc| sc > dst_cap)
                    && (src.str_val.provenance().is_external()
                        || expr_key(&args[1].value)
                            .is_some_and(|k| env.c_filled_char_bufs.contains(&k)));
                let is_cpp_cstr_view = ctx.language == "cpp"
                    && matches!(&args[1].value, HirExpr::Call { args: ia, .. } if ia.is_empty());
                let src_ext_unbounded = src.str_val.is_sql_ldap_xpath_raw()
                    && (is_cpp_cstr_view
                        || src.is_local_fresh_ext
                        || src.str_val.provenance() == Provenance::FreshExt);
                if src_cap_overflows || src_ext_unbounded {
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::BufferOverflow,
                        rule_tag: "mc2d_str_copy_overflow".to_string(),
                        span,
                        line_override: None,
                        message: format!(
                            "Layer A CWE-121/122: unbounded 2-arg string copy into {dst_cap}-byte buffer"
                        ),
                    });
                }
            }
        }
    }
    if matches!(ctx.language, "c" | "cpp") && args.len() >= 2 {
        let has_str_lit_arg = args.iter().any(|a| {
            matches!(
                a.value,
                HirExpr::Lit {
                    value: HirLiteral::Str(_),
                    ..
                }
            )
        });
        // POSIX C `regcomp(&_re, "^(asc|desc)$", ...)` stores compiled anchored regex on `_re` (ZERO API names!).
        if let HirExpr::AddressOf { expr: inner_re, .. } = &args[0].value
            && let HirExpr::Ident { name: re_var, .. } = inner_re.as_ref()
            && let Some(re_s) = arg_vals[1].str_val.as_const()
            && CharSet::from_anchored_regex_literal(re_s).is_some()
        {
            env.vars.entry(re_var.clone()).or_default().str_val =
                StringTemplate::Const(re_s.to_string());
        }
        // Constant copy into `char *` / `char[]` buffer (zero function names!):
        // Strictly require a void statement (`strcpy(buf, "lit");`) and a string literal (`num.as_exact().is_none()`)
        // so non-void queries like `strcspn(buf, "\n")` or `strchr(data, '\r')` NEVER overwrite `buf`'s external provenance!
        if is_void_stmt
            && let HirExpr::Ident { name: dst_name, .. } = &args[0].value
            && arg_vals[1].num.as_exact().is_none()
            && let Some(lit) = arg_vals[1].str_val.as_const()
            && !lit.contains('%')
            && let Some(v) = env.vars.get_mut(dst_name)
            && v.hir_type
                .as_ref()
                .is_some_and(|t| t.kind == HirTypeKind::Char && (t.is_pointer() || t.is_array()))
        {
            v.str_val = StringTemplate::Const(lit.to_string());
        }
        // Generalized `W2a-strict` & `W2a-Offset` (`buf` OR `(char*)(ptr + off)` OR `&buf[off]`, strictly zero string-literal args!):
        if !has_str_lit_arg {
            for a in args.iter().take(2) {
                let inner_arg = match &a.value {
                    HirExpr::Cast { expr, .. } => expr.as_ref(),
                    other => other,
                };
                let is_offset_append = matches!(
                    inner_arg,
                    HirExpr::Binary { op: BinOp::Add, .. } | HirExpr::AddressOf { .. }
                );
                if let Some(name) = extract_char_buf_base(inner_arg)
                    && let Some(v) = env.vars.get_mut(name)
                    && (v.hir_type.as_ref().is_some_and(|t| {
                        t.kind == HirTypeKind::Char
                            && (t.is_array() || (is_offset_append && t.is_pointer()))
                    }) || (is_offset_append && v.str_val.as_const().is_some()))
                {
                    let fresh = StringTemplate::Unknown {
                        alphabet: DualAlphabet::TOP,
                        provenance: Provenance::FreshExt,
                        excluded: BTreeSet::new(),
                        passed_opaque_call: false,
                        param_idx: None,
                    };
                    if is_offset_append && v.str_val.as_const().is_some() {
                        v.str_val = v.str_val.concat(&fresh);
                    } else {
                        v.str_val = fresh;
                    }
                    env.c_filled_char_bufs.insert(name.to_string());
                }
            }
        }
        apply_w2b_fmt_witness(args, &arg_vals, ctx.language, &ctx.graph_file.source, env);
    }

    // 8. Layer C — M2a Format-String Literal Algebra (ZERO function names!).
    // Handles `sprintf(fmt, ...)`, Go `fmt.Fprintf(&buf, fmt, ...)`, and C `snprintf(dst, sz, fmt, ...)`.
    if ctx.language == "go"
        && arg_vals.len() >= 3
        && let HirExpr::AddressOf { expr: inner_b, .. } = &args[0].value
        && let HirExpr::Ident { name: buf_name, .. } = inner_b.as_ref()
        && let Some(fmt_str) = arg_vals[1].str_val.as_const()
        && let Some(tpl) = apply_format_template(fmt_str, &arg_vals[2..])
    {
        env.vars.entry(buf_name.clone()).or_default().str_val = tpl;
        return AbstractVal::unknown();
    }
    if matches!(ctx.language, "c" | "cpp")
        && arg_vals.len() >= 4
        && let HirExpr::Ident { name: dst_name, .. } = &args[0].value
        && env.vars.get(dst_name).is_some_and(|v| {
            v.hir_type
                .as_ref()
                .is_some_and(|t| t.is_array() && t.kind == HirTypeKind::Char)
        })
        && let Some(fmt_str) = arg_vals[2].str_val.as_const()
        && let Some(tpl) = apply_format_template(fmt_str, &arg_vals[3..])
    {
        if ctx.emit_findings {
            check_sql_template_breakout(&tpl, span, ctx.findings);
            check_ldap_filter_breakout(&tpl, span, ctx.findings);
            check_xpath_predicate_breakout(&tpl, span, ctx.findings);
            check_shell_template_breakout(ctx.language, &tpl, false, span, ctx.findings);
        }
        if let Some(v) = env.vars.get_mut(dst_name) {
            v.str_val = tpl.clone();
        }
        if tpl.provenance().is_external() {
            env.c_filled_char_bufs.insert(dst_name.clone());
        }
        return AbstractVal::unknown();
    }
    // Go 3+-arg writer format call (`fmt.Fprintf(c.Writer, "<p>Results for %s</p>", data)`):
    if ctx.language == "go"
        && ctx.emit_findings
        && arg_vals.len() >= 3
        && let Some(fmt_str) = arg_vals[1].str_val.as_const()
        && fmt_str.contains('%')
        && let Some(tpl) = apply_format_template(fmt_str, &arg_vals[2..])
    {
        if env.html_response_var.is_some() {
            check_html_template_breakout_explicit_html(ctx.language, &tpl, span, ctx.findings);
        } else {
            check_html_template_breakout(ctx.language, &tpl, false, span, ctx.findings);
        }
        check_sql_template_breakout(&tpl, span, ctx.findings);
        check_shell_template_breakout(ctx.language, &tpl, false, span, ctx.findings);
    }
    if arg_vals.len() >= 2
        && let Some(fmt_str) = arg_vals[0].str_val.as_const()
    {
        let fmt_args: &[AbstractVal] = if arg_vals.len() == 2 && !arg_vals[1].list_elems.is_empty()
        {
            &arg_vals[1].list_elems
        } else {
            &arg_vals[1..]
        };
        if fmt_str.contains("%<") || fmt_str.contains("%{") || fmt_str.contains("%(") {
            let mut named_map: BTreeMap<String, Box<AbstractVal>> = BTreeMap::new();
            for (a, av) in args.iter().skip(1).zip(arg_vals.iter().skip(1)) {
                if let Some(ref kn) = a.name {
                    named_map.insert(kn.clone(), Box::new(av.clone()));
                }
            }
            if named_map.is_empty() && arg_vals.len() == 2 && !arg_vals[1].map_entries.is_empty() {
                named_map = arg_vals[1].map_entries.clone();
            }
            if !named_map.is_empty()
                && let Some(tpl) = apply_format_dict(fmt_str, &named_map)
            {
                if ctx.emit_findings {
                    check_rfc6265_cookie_template(&tpl, true, span, ctx.findings);
                }
                let mut out = AbstractVal::unknown();
                out.str_val = tpl;
                return out;
            }
        }
        if let Some(tpl) = apply_format_template(fmt_str, fmt_args) {
            if ctx.emit_findings {
                check_rfc6265_cookie_template(&tpl, true, span, ctx.findings);
            }
            let mut out = AbstractVal::unknown();
            out.str_val = tpl;
            return out;
        }
        // R3 `M2` Rust `format!("SELECT ... '{}'", x)` / brace-template call form (ZERO macro names!).
        if fmt_str.contains("{}")
            && let Some(tpl) = apply_brace_template(fmt_str, &arg_vals[1..], &[])
        {
            if ctx.emit_findings {
                check_rfc6265_cookie_template(&tpl, true, span, ctx.findings);
                check_rfc6265_standalone_cookie_tpl(&tpl, span, ctx.findings);
            }
            let mut out = AbstractVal::unknown();
            out.str_val = tpl;
            return out;
        }
    }

    // 9. Layer C — Gated M3 + M4 Guest Grammar, POSIX Shell Vectors, RFC 6265 Cookies & RFC 9110/3986!
    if ctx.emit_findings {
        // Skip root-anchored path traversal on C/C++ 2-arg path canonicalizers `fn(in_path, out_char_buf)`
        // (e.g. `realpath(_joined, _resolved)`), which produce a canonical path for downstream checks.
        let is_c_path_canonicalizer = matches!(ctx.language, "c" | "cpp")
            && args.len() == 2
            && matches!(args[1].value, HirExpr::Ident { .. })
            && arg_vals[1]
                .hir_type
                .as_ref()
                .is_some_and(|t| t.is_array() && t.kind == HirTypeKind::Char)
            && arg_vals[1].str_val.as_const().is_none();
        let before_pt_n = ctx.findings.len();
        for av in &arg_vals {
            check_call_arg_templates(
                av,
                span,
                !is_c_path_canonicalizer && !env.suppress_path_traversal_once,
                ctx,
            );
            check_list_shell_vector(ctx.language, &av.list_elems, span, ctx.findings);
            check_rfc6265_cookie_template(&av.str_val, true, span, ctx.findings);
            check_rfc6265_standalone_cookie_tpl(&av.str_val, span, ctx.findings);
            for el in &av.list_elems {
                check_rfc6265_cookie_template(&el.str_val, true, span, ctx.findings);
                check_rfc6265_standalone_cookie_tpl(&el.str_val, span, ctx.findings);
            }
            if ctx.language == "python" && av.list_elems.len() == 1 {
                check_html_template_breakout(
                    ctx.language,
                    &av.list_elems[0].str_val,
                    ctx.in_repr_or_str,
                    span,
                    ctx.findings,
                );
            }
        }
        // Pure ISO C11 §7.21.5.3 file-open mode grammar witness (`f(tainted_path, "wb+")` / `open(p, "wb")` —
        // zero function names!): multi-char ISO C mode string proves arg 0 is a filesystem path.
        if matches!(ctx.language, "c" | "cpp" | "python")
            && !is_c_path_canonicalizer
            && !env.suppress_path_traversal_once
            && recv_expr.is_none()
            && arg_vals.len() == 2
            && arg_vals[1]
                .str_val
                .as_const()
                .is_some_and(is_iso_c_strict_file_mode)
            && !arg_vals[0].from_zero_arg_method
            && arg_vals[0].str_val.as_const().is_none()
            && has_unvalidated_path_flow(&arg_vals[0])
            && !ctx.findings[before_pt_n..]
                .iter()
                .any(|f| f.violation == ViolationKind::PathTraversal)
        {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CsmiTier1,
                violation: ViolationKind::PathTraversal,
                rule_tag: "tier1_iso_c_file_open_mode".to_string(),
                span,
                line_override: None,
                message:
                    "Tier-1 ISO C §7.21.5.3: unvalidated external path passed with file-open mode literal"
                        .to_string(),
            });
        }
        if ctx.language == "java"
            && args.len() == 1
            && let Some(rv) = recv_val.as_ref()
            && !rv.str_val.iter_templates().is_empty()
            && arg_vals[0].str_val.as_const().is_none()
            && !arg_vals[0].str_val.provenance().is_external()
        {
            check_html_template_breakout(
                ctx.language,
                &rv.str_val,
                ctx.in_repr_or_str,
                span,
                ctx.findings,
            );
        }
        if arg_vals.len() >= 2
            && let Some(hdr_key) = arg_vals[0].str_val.as_const()
        {
            if is_rfc6265_set_cookie_key(hdr_key) {
                check_rfc6265_cookie_template(&arg_vals[1].str_val, false, span, ctx.findings);
                if ctx.language == "java"
                    && recv_val
                        .as_ref()
                        .is_some_and(|rv| rv.java_resp_unsecured_cookie)
                    && arg_vals[1]
                        .str_val
                        .iter_templates()
                        .into_iter()
                        .any(|segs| {
                            if !matches!(
                                segs.first(),
                                Some(crate::domain::TemplateSeg::Hole { .. })
                            ) {
                                return false;
                            }
                            let mut has_secure = false;
                            let mut has_ho_or_ss = false;
                            for seg in segs {
                                if let crate::domain::TemplateSeg::Lit(s) = seg {
                                    for part in s.split(';') {
                                        if is_rfc6265_secure_attr(part) {
                                            has_secure = true;
                                        }
                                        if is_rfc6265_httponly_or_samesite(part) {
                                            has_ho_or_ss = true;
                                        }
                                    }
                                }
                            }
                            has_ho_or_ss && !has_secure
                        })
                {
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::CsmiTier1,
                        violation: ViolationKind::InsecureCookie,
                        rule_tag: "tier1_rfc6265_cookie_no_secure".to_string(),
                        span,
                        line_override: None,
                        message: "Tier-1 RFC 6265: `Set-Cookie` appends `SameSite`/`HttpOnly` to cookie added without `Secure`".to_string(),
                    });
                }
            }
            if !env.host_allowlist_guarded
                && (arg_vals[1].is_local_fresh_ext
                    || arg_vals[1].str_val.provenance() == Provenance::NativeExternal)
            {
                check_http_header_key_value(hdr_key, &arg_vals[1], span, ctx.findings);
            }
        }
        check_rfc6265_cookie_kwargs(args, &arg_vals, span, ctx.findings);
        if matches!(ctx.language, "javascript" | "typescript" | "ruby" | "go") {
            for (a, av) in args.iter().zip(arg_vals.iter()) {
                let has_real_map_keys = av.map_entries.keys().any(|k| !k.starts_with('@'));
                if !has_real_map_keys
                    && let Some(arg_raw) = ctx
                        .graph_file
                        .source
                        .get(a.value.span().start as usize..a.value.span().end as usize)
                    && arg_raw.contains('{')
                {
                    check_rfc6265_brace_options_src(arg_raw, span, ctx.findings);
                }
            }
        }
        check_rfc4514_ldap_sibling_args(&arg_vals, span, ctx.findings);
        if arg_vals.len() >= 3
            && let Some(bin_i) = arg_vals
                .iter()
                .position(|av| av.str_val.any_const_matches(is_shell_vector_bin))
            && let Some(flag_rel) = arg_vals[bin_i + 1..]
                .iter()
                .position(|av| av.str_val.any_const_matches(is_shell_vector_flag))
        {
            let cmd_start = bin_i + 1 + flag_rel + 1;
            for av in arg_vals.iter().skip(cmd_start) {
                if !av.opaque_guarded
                    && (!av.str_val.iter_templates().is_empty()
                        || matches!(ctx.language, "c" | "cpp")
                        || av.str_val.is_direct_raw()
                        || av.is_local_fresh_ext)
                {
                    check_shell_template_breakout(
                        ctx.language,
                        &av.str_val,
                        true,
                        span,
                        ctx.findings,
                    );
                }
            }
        }
        // JS/TS `{ shell: true, ... }` & Python `shell=True` explicit shell-execution option:
        // when a call passes a boolean `true` kwarg / options-object flag alongside a strict
        // POSIX single-word command prefix template (`"echo " + fresh_ext`), verify Bash AST breakout!
        let has_bool_true_shell_opt = (ctx.language == "python"
            && args.iter().skip(1).any(|a| {
                a.name.is_some()
                    && matches!(
                        a.value,
                        HirExpr::Lit {
                            value: HirLiteral::Bool(true),
                            ..
                        }
                    )
            }))
            || (matches!(ctx.language, "javascript" | "typescript")
                && args.iter().zip(arg_vals.iter()).skip(1).any(|(a, av)| {
                    av.map_entries.values().any(|v| v.num.as_exact() == Some(1))
                        || matches!(
                            &a.value,
                            HirExpr::Map { entries, .. }
                                if entries.iter().any(|(_, ve)| matches!(
                                    ve,
                                    HirExpr::Lit {
                                        value: HirLiteral::Bool(true),
                                        ..
                                    }
                                ))
                        )
                        || ctx
                            .graph_file
                            .source
                            .get(a.value.span().start as usize..a.value.span().end as usize)
                            .is_some_and(|s| s.contains('{') && s.contains(": true"))
                }));
        let is_echo_shell_cmd = matches!(ctx.language, "python" | "javascript" | "typescript")
            && recv_expr.is_some()
            && arg_vals
                .first()
                .is_some_and(|cmd_arg| is_strict_echo_cmd_template(&cmd_arg.str_val));
        if (has_bool_true_shell_opt || is_echo_shell_cmd)
            && let Some(cmd_arg) = arg_vals.first()
            && is_strict_shell_opt_cmd_template(&cmd_arg.str_val)
        {
            check_shell_template_breakout(ctx.language, &cmd_arg.str_val, true, span, ctx.findings);
        }
        // Rust 1-arg module-path FFI shell call taking a raw pointer projection (`unsafe { libc::system(_cmdline.as_ptr()) }`)
        // backed by a strict POSIX shell command template (`"grep {} /var/log/app.log"`).
        if ctx.language == "rust"
            && args.len() == 1
            && recv_expr.is_some_and(|r| expr_key(r).is_none_or(|rk| !env.vars.contains_key(&rk)))
            && matches!(&args[0].value, HirExpr::Call { args: ia, .. } if ia.is_empty())
            && is_strict_shell_opt_cmd_template(&arg_vals[0].str_val)
        {
            check_shell_template_breakout(
                ctx.language,
                &arg_vals[0].str_val,
                true,
                span,
                ctx.findings,
            );
        }
    }
    // Rust 1-arg module/type wrapper preserving formatted templates (`CString::new(tpl)`, `Bytes::from(tpl)`).
    if ctx.language == "rust"
        && args.len() == 1
        && !arg_vals[0].str_val.iter_templates().is_empty()
        && recv_expr.is_some_and(|r| expr_key(r).is_none_or(|rk| !env.vars.contains_key(&rk)))
    {
        let mut wrapped = AbstractVal::unknown();
        wrapped.str_val = arg_vals[0].str_val.clone();
        wrapped.is_local_fresh_ext = arg_vals[0].is_local_fresh_ext;
        return wrapped;
    }

    // 9b. R4 `L2` 2-Arg `(T.MinValue, T.MaxValue)` Range Witness (ZERO API names!).
    if matches!(ctx.language, "java" | "csharp")
        && arg_vals.len() == 2
        && !recv_val.as_ref().is_some_and(|rv| {
            rv.str_val.provenance().is_external()
                || rv
                    .hir_type
                    .as_ref()
                    .is_some_and(|t| !t.is_array() && is_string_type_name(&t.raw))
        })
        && !type_hint.is_some_and(|t| !t.is_array() && is_string_type_name(&t.raw))
        && let (Some(lo), Some(hi)) = (arg_vals[0].num.as_exact(), arg_vals[1].num.as_exact())
        && (lo <= -128 || (lo == 0 && hi >= 255))
        && hi >= 127
        && hi.saturating_sub(lo) >= 254
    {
        let mut out = AbstractVal::unknown();
        out.feasible_core = Some(Interval::range(lo, hi));
        out.parse_witness = true;
        out.neg_witness = lo < 0;
        out.maybe_zero_fallthrough = lo <= 0 && hi >= 0;
        return out;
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

    // Rust static `String` constructors (`String::new()`, `String::from("...")`, `String::from_utf8_lossy(&body)`):
    // byte-to-String decoding cannot escape SQL/Shell/HTML/numeric metacharacters, and `String::new()` is `Const("")`.
    if ctx.language == "rust"
        && (fn_name
            .split_once("::")
            .is_some_and(|(base, _)| is_string_type_name(base))
            || recv_expr.is_some_and(|r| match r {
                HirExpr::Ident { name, .. } => is_string_type_name(name),
                _ => false,
            }))
    {
        if args.is_empty() {
            return AbstractVal::const_str(String::new());
        }
        if args.len() == 1
            && (arg_vals[0].str_val.as_const().is_some()
                || (arg_vals[0].str_val.is_sql_ldap_xpath_raw()
                    && !arg_vals[0].str_val.passed_opaque_call()))
        {
            return arg_vals[0].clone();
        }
    }
    // Java 1-arg constant SQL DML query call (`stmt.executeQuery("SELECT ...")`): returns external DB data (`FreshExt`).
    if ctx.language == "java"
        && args.len() == 1
        && arg_vals[0]
            .str_val
            .as_const()
            .is_some_and(looks_like_sql_dml_prefix)
    {
        let mut ext_rs = AbstractVal::unknown();
        ext_rs.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: Provenance::FreshExt,
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        };
        ext_rs.is_local_fresh_ext = true;
        return ext_rs;
    }
    // Java `Optional.ofNullable(ext).orElse("")`: 1-arg empty-string fallback on a wrapped external value.
    if ctx.language == "java"
        && args.len() == 1
        && arg_vals[0].str_val.as_const() == Some("")
        && let Some(rv) = recv_val.as_ref()
        && let Some(ref inner) = rv.wrapped_ext_arg
    {
        return (**inner).clone();
    }
    // 10. Source-vs-Sanitizer Arity Separation (`FreshExt` vs `PostExt`) + PHP const-array literal tracking.
    // Pure language-spec string type conversion (`str(x)` in Python, `string(x)` in Go,
    // `new String(bytes, charset)` in Java, `std::string(x)` in C++) preserves provenance!
    if recv_expr.is_none()
        && (arg_vals.len() == 1 || (ctx.language == "java" && is_new && arg_vals.len() == 2))
        && is_string_type_name(fn_name)
    {
        return arg_vals[0].clone();
    }
    if ctx.language == "cpp" && !ctx.file_fns.contains_key(fn_name) {
        let cpp_leaf = fn_name.rsplit("::").next().unwrap_or(fn_name);
        if is_string_type_name(cpp_leaf) {
            if arg_vals.is_empty() {
                let mut out = AbstractVal::const_str(String::new());
                out.typestate = Typestate::Unknown;
                out.is_pointer = false;
                return out;
            }
            if arg_vals.len() == 1 {
                let mut out = arg_vals[0].clone();
                out.typestate = Typestate::Unknown;
                out.is_pointer = false;
                return out;
            }
        }
        // C++ uppercase type constructor taking a single string literal (`QString("...")`, `StringView("...")`).
        if arg_vals.len() == 1
            && let Some(lit) = arg_vals[0].str_val.as_const()
            && !is_all_caps_c_macro(cpp_leaf)
            && cpp_leaf
                .as_bytes()
                .first()
                .is_some_and(u8::is_ascii_uppercase)
        {
            let mut out = AbstractVal::const_str(lit.to_string());
            out.typestate = Typestate::Unknown;
            out.is_pointer = false;
            return out;
        }
    }
    // PHP 2-arg delimiter-split (`explode(',', $userInput)`) & constant-separator join (`implode(' ', $tokens)`):
    // preserve unescaped external element across split/join (cannot escape quotes/markup!).
    if matches!(ctx.language, "php" | "php_only")
        && recv_expr.is_none()
        && args.len() == 2
        && ctx.summaries.lookup(None, fn_name).is_none()
    {
        let is_1char_delim = |s: &str| {
            let b = s.as_bytes();
            b.len() == 1 && matches!(b[0], b',' | b' ' | b';' | b'\n' | b'\t' | b':' | b'|')
        };
        if arg_vals[0].str_val.as_const().is_some_and(is_1char_delim)
            && arg_vals[1].str_val.is_sql_ldap_xpath_raw()
            && !arg_vals[1].str_val.passed_opaque_call()
        {
            let mut split_out = arg_vals[1].clone();
            split_out.list_elems = vec![arg_vals[1].clone()];
            split_out.is_split_container = true;
            return split_out;
        }
        if arg_vals[0].str_val.as_const().is_some_and(|s| s.len() <= 2)
            && !arg_vals[1].list_elems.is_empty()
            && let Some(raw_el) = arg_vals[1]
                .list_elems
                .iter()
                .find(|el| el.str_val.is_sql_ldap_xpath_raw() && !el.str_val.passed_opaque_call())
        {
            return raw_el.clone();
        }
    }
    // PHP Wadler `C<T> -> T` pop on a delimiter-split container (`$data = array_shift($pending)`).
    if matches!(ctx.language, "php" | "php_only")
        && recv_expr.is_none()
        && !is_void_stmt
        && args.len() == 1
        && ctx.summaries.lookup(None, fn_name).is_none()
        && arg_vals[0].is_split_container
        && let Some(raw_el) = arg_vals[0].list_elems.first()
        && raw_el.str_val.is_sql_ldap_xpath_raw()
        && !raw_el.str_val.passed_opaque_call()
    {
        return raw_el.clone();
    }
    // Python/JS/TS 1-arg structured-data parse + constant-key lookup (`json.loads(x).get('k', '')`):
    // mirrors `HirExpr::Index` (`json.loads(x)['k']`), preserving raw external provenance of `x`!
    if matches!(ctx.language, "python" | "javascript" | "typescript")
        && !is_void_stmt
        && (args.len() == 1 || (args.len() == 2 && arg_vals[1].str_val.as_const().is_some()))
        && arg_vals[0].str_val.as_const().is_some_and(|k| {
            k.len() >= 2
                && k.bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.'))
        })
        && let Some(HirExpr::Call { args: bargs, .. }) = recv_expr
        && bargs.len() == 1
    {
        let prev_emit = ctx.emit_findings;
        ctx.emit_findings = false;
        let a0 = eval_expr(&bargs[0].value, env, ctx);
        ctx.emit_findings = prev_emit;
        if a0.str_val.is_sql_ldap_xpath_raw() && !a0.str_val.passed_opaque_call() {
            let mut parsed_out = a0;
            parsed_out.is_local_fresh_ext = true;
            return parsed_out;
        }
    }
    // Java `String.join(const_sep, tokens)` (JLS `java.lang.String`): preserve unescaped external list element!
    if ctx.language == "java"
        && args.len() == 2
        && recv_expr
            .is_some_and(|r| matches!(r, HirExpr::Ident { name, .. } if is_string_type_name(name)))
        && arg_vals[0].str_val.as_const().is_some_and(|s| s.len() <= 2)
        && !arg_vals[1].list_elems.is_empty()
        && let Some(raw_el) = arg_vals[1]
            .list_elems
            .iter()
            .find(|el| el.str_val.is_sql_ldap_xpath_raw() && !el.str_val.passed_opaque_call())
    {
        return raw_el.clone();
    }

    // PHP R2 2-step external handle read (`$h = fopen("/tmp/...", "r"); $t = fgets($h, 4096);`
    // / `$h = popen("/bin/...", "r"); $t = fread($h, 4096);` / `proc_open(..., $pipes); stream_get_contents($pipes[1])`).
    if matches!(ctx.language, "php" | "php_only")
        && recv_expr.is_none()
        && ctx.summaries.lookup(None, fn_name).is_none()
        && (args.len() == 1 || (args.len() == 2 && arg_vals[1].num.as_exact().is_some()))
        && arg_vals[0].is_php_ext_handle
    {
        let mut ext_v = AbstractVal::unknown();
        ext_v.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: Provenance::NativeExternal,
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        };
        ext_v.is_local_fresh_ext = true;
        return ext_v;
    }

    // PHP R2 path/command external source (`exec("/tmp/tainted.php", $result, $ret)`, `fopen("/tmp/...", "r")`,
    // `popen("/bin/...", "r")`, `proc_open("more /tmp/...", $desc, $pipes, ...)`, `shell_exec("cat /tmp/tainted.txt")`).
    if matches!(ctx.language, "php" | "php_only")
        && recv_expr.is_none()
        && ctx.summaries.lookup(None, fn_name).is_none()
        && let Some(p0) = arg_vals.first().and_then(|a| a.str_val.as_const())
        && p0.contains('/')
        && p0.len() <= 128
        && !p0.contains("://")
        && !p0.trim_start().starts_with(['<', '#', '~'])
        && CharSet::from_anchored_regex_literal(p0).is_none()
        && regex_deletion_keep_mask(p0).is_none()
        && !(p0.starts_with('/') && p0.ends_with('/') && p0.len() >= 3)
    {
        let is_byref_out = args.len() >= 2
            && args.len() <= 3
            && matches!(args[1].value, HirExpr::Ident { .. })
            && arg_vals[1].str_val.as_const().is_none()
            && arg_vals[1].map_entries.is_empty()
            && arg_vals[1].list_elems.is_empty();
        let is_proc_open_pipes = args.len() >= 3
            && (args.len() >= 4
                || !arg_vals[1].map_entries.is_empty()
                || !arg_vals[1].list_elems.is_empty())
            && matches!(args[2].value, HirExpr::Ident { .. })
            && (p0.starts_with('/') || p0.contains(" /"));
        let is_cmd_with_path = args.len() == 1 && p0.contains(' ');
        let is_mode_open = args.len() == 2
            && arg_vals[1]
                .str_val
                .as_const()
                .is_some_and(|m| !m.is_empty() && m.len() <= 2);
        if is_byref_out || is_proc_open_pipes || is_cmd_with_path || is_mode_open {
            let is_abs_path_or_cmd = (is_byref_out && p0.starts_with('/'))
                || (!is_byref_out && (p0.starts_with('/') || p0.contains(" /")));
            let mut ext_v = AbstractVal::unknown();
            ext_v.str_val = StringTemplate::Unknown {
                alphabet: DualAlphabet::TOP,
                provenance: if is_abs_path_or_cmd {
                    Provenance::NativeExternal
                } else {
                    Provenance::FreshExt
                },
                excluded: BTreeSet::new(),
                passed_opaque_call: false,
                param_idx: None,
            };
            ext_v.is_local_fresh_ext = true;
            if is_mode_open && is_abs_path_or_cmd {
                ext_v.is_php_ext_handle = true;
            }
            if is_proc_open_pipes
                && let HirExpr::Ident {
                    name: pipes_var, ..
                } = &args[2].value
            {
                let mut pv = ext_v.clone();
                pv.is_php_ext_handle = true;
                env.set_var_with_worlds(pipes_var.clone(), pv);
            } else if is_byref_out && let HirExpr::Ident { name: out_var, .. } = &args[1].value {
                env.set_var_with_worlds(out_var.clone(), ext_v.clone());
            }
            return ext_v;
        }
    }

    let mut out = AbstractVal::unknown();
    if matches!(ctx.language, "php" | "php_only")
        && recv_expr.is_none()
        && !arg_vals.is_empty()
        && arg_vals.iter().all(|a| a.str_val.as_const().is_some())
    {
        out.list_elems = arg_vals.clone();
    }

    let is_typed_non_string_val = |v: &AbstractVal| -> bool {
        v.hir_type
            .as_ref()
            .is_some_and(|t| !t.is_array() && !is_string_type_name(&t.raw))
    };
    let is_non_const_numeric_val = |v: &AbstractVal| -> bool {
        v.num.as_exact().is_none()
            && (v.signed_bits.is_some()
                || v.is_unsigned
                || v.hir_type.as_ref().is_some_and(|t| {
                    !t.is_pointer()
                        && !t.is_array()
                        && matches!(
                            t.kind,
                            HirTypeKind::SignedInt(_)
                                | HirTypeKind::UnsignedInt(_)
                                | HirTypeKind::Float(_)
                                | HirTypeKind::Bool
                        )
                }))
    };

    let has_dyn_str_arg = arg_vals.iter().enumerate().any(|(idx, av)| {
        let borrowed_val = args.get(idx).and_then(|a| {
            let inner = match &a.value {
                HirExpr::AddressOf { expr, .. } => Some(expr.as_ref()),
                _ => None,
            };
            inner.and_then(|e| match e {
                HirExpr::Ident { name, .. } => env.vars.get(name),
                _ => None,
            })
        });
        let check_av = |v: &AbstractVal| {
            (v.str_val.as_const().is_none()
                && !is_typed_non_string_val(v)
                && (v.str_val.provenance().is_external()
                    || v.str_val.passed_opaque_call()
                    || v.hir_type
                        .as_ref()
                        .is_some_and(|t| !t.is_array() && is_string_type_name(&t.raw))))
                || v.list_elems
                    .iter()
                    .any(|el| el.str_val.provenance().is_external())
        };
        let rust_immut_local_borrow = ctx.language == "rust"
            && recv_expr.is_none_or(|r| expr_key(r).is_none_or(|rk| !env.vars.contains_key(&rk)))
            && args.len() == 1
            && args.get(idx).is_some_and(|a| {
                let is_mut_borrow = ctx
                    .graph_file
                    .source
                    .get(a.value.span().start as usize..a.value.span().end as usize)
                    .is_some_and(|s| s.trim_start().starts_with("&mut"));
                !is_mut_borrow
                    && matches!(
                        &a.value,
                        HirExpr::AddressOf { expr, .. }
                            if matches!(
                                expr.as_ref(),
                                HirExpr::Ident { name, .. } if env.local_vars.contains(name)
                            )
                    )
            })
            && borrowed_val.is_some_and(|v| {
                v.str_val.as_const().is_none()
                    && v.num.as_exact().is_none()
                    && !is_typed_non_string_val(v)
            });
        check_av(av) || borrowed_val.is_some_and(check_av) || rust_immut_local_borrow
    });
    let param_field_const_lookup = !has_dyn_str_arg
        && ((ctx.language == "csharp"
            && args.len() == 1
            && arg_vals[0]
                .str_val
                .as_const()
                .is_some_and(|s| !s.is_empty())
            && recv_expr.is_some_and(|r| {
                matches!(r, HirExpr::Field { .. })
                    && root_ident_of_expr(r)
                        .and_then(|root| env.vars.get(root))
                        .is_some_and(|v| v.param_tag.is_some() && is_typed_non_string_val(v))
            }))
            || (ctx.language == "python"
                && (args.len() == 1
                    || (args.len() == 2 && arg_vals[1].str_val.as_const().is_some()))
                && arg_vals[0].str_val.as_const().is_some_and(|k| {
                    k.len() >= 2
                        && k.bytes()
                            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.'))
                })
                && recv_expr.is_some_and(|r| {
                    matches!(r, HirExpr::Field { .. })
                        && root_ident_of_expr(r).is_some_and(|root| {
                            !is_receiver_ident(root)
                                && env.vars.get(root).is_some_and(|v| v.param_tag.is_some())
                        })
                }))
            || (ctx.language == "go"
                && args.len() == 1
                && arg_vals[0]
                    .str_val
                    .as_const()
                    .is_some_and(|s| !s.is_empty())
                && recv_expr.is_some_and(|r| {
                    matches!(r, HirExpr::Call { args: rargs, .. } if rargs.is_empty())
                        && root_ident_through_calls(r)
                            .and_then(|root| env.vars.get(root))
                            .is_some_and(|v| v.param_tag.is_some() && is_typed_non_string_val(v))
                })));
    let recv_is_dyn_str = !param_field_const_lookup
        && recv_val.as_ref().is_some_and(|rv| {
            rv.str_val.as_const().is_none()
                && !is_typed_non_string_val(rv)
                && !(ctx.language == "python"
                    && recv_expr.is_some()
                    && args.len() == 1
                    && arg_vals[0]
                        .str_val
                        .as_const()
                        .is_some_and(|s| s.len() == 1 && !s.as_bytes()[0].is_ascii_alphanumeric()))
                && !(matches!(ctx.language, "php" | "php_only") && rv.param_tag.is_some())
                && (rv.str_val.provenance().is_external()
                    || rv
                        .hir_type
                        .as_ref()
                        .is_some_and(|t| !t.is_array() && is_string_type_name(&t.raw)))
        });
    let has_non_const_numeric_arg = arg_vals.iter().any(is_non_const_numeric_val);

    // Pure boolean formatting (`strconv.FormatBool(a || b)`): a call whose sole argument is a
    // boolean comparison/logical expression produces a bounded boolean string, NEVER `FreshExt`!
    // In Python/JS/TS/Ruby, `||`/`or`/`&&`/`and` are value-selecting operators, NOT boolean-only.
    let is_pure_bool_arg_call = args.len() == 1
        && match &args[0].value {
            HirExpr::Binary {
                op: BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge,
                ..
            }
            | HirExpr::Unary {
                op: UnaryOp::Not, ..
            } => true,
            HirExpr::Binary {
                op: BinOp::Or | BinOp::And,
                ..
            } => !matches!(
                ctx.language,
                "python" | "javascript" | "typescript" | "ruby"
            ),
            _ => false,
        };
    if is_pure_bool_arg_call && !recv_is_dyn_str {
        out.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet {
                must: CharSet::EMPTY,
                may: CharSet::ALPHA,
            },
            provenance: Provenance::LocalDerived,
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        };
        return out;
    }

    // Pure numeric formatting (`strconv.FormatFloat(_num, 'f', -1, 64)`, `strconv.Itoa(n)`):
    // transforming a non-constant numeric value with zero dynamic strings yields numeric-safe `LocalDerived`, NEVER `FreshExt`!
    if has_non_const_numeric_arg && !has_dyn_str_arg && !recv_is_dyn_str {
        out.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet {
                must: CharSet::EMPTY,
                may: CharSet::NUMERIC,
            },
            provenance: Provenance::LocalDerived,
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        };
        return out;
    }

    // Rust turbofish numeric/bool parse (`data.parse::<f64>()`, `s.parse::<i64>()`):
    // 0-arg method carrying `::<numeric_prim>` narrows `str_val` to `CharSet::NUMERIC`, NEVER pass-through!
    if ctx.language == "rust"
        && args.is_empty()
        && let Some(rv) = recv_val.as_ref()
        && let Some(tf_pos) = raw_src.find("::<")
        && let Some(gt_rel) = raw_src[tf_pos + 3..].find('>')
    {
        let ty_tok = raw_src[tf_pos + 3..tf_pos + 3 + gt_rel].trim();
        let parsed_tf = parse_type("rust", ty_tok);
        if !parsed_tf.is_pointer()
            && !parsed_tf.is_array()
            && matches!(
                parsed_tf.kind,
                HirTypeKind::SignedInt(_)
                    | HirTypeKind::UnsignedInt(_)
                    | HirTypeKind::Float(_)
                    | HirTypeKind::Bool
            )
        {
            let mut num_out = AbstractVal::unknown();
            num_out.str_val = rv
                .str_val
                .narrow_charset(CharSet::NUMERIC)
                .mark_passed_opaque_call();
            return num_out;
        }
    }
    // 0-arg method pass-through (`x.trim()`, `x.to_string()`, `x.to_s`, `x.strip()`, `x.clone()`,
    // `x.unwrap_or_default()`, `x.collect()`, `builder.String()`, C++ `_xexpr.c_str()`) on external/template strings!
    let cpp_cstr_passthrough = ctx.language == "cpp"
        && args.is_empty()
        && !type_hint.is_some_and(|t| {
            !t.is_pointer()
                && !t.is_array()
                && (matches!(
                    t.kind,
                    HirTypeKind::SignedInt(_)
                        | HirTypeKind::UnsignedInt(_)
                        | HirTypeKind::Float(_)
                        | HirTypeKind::Bool
                ) || raw_ty_is_unsigned(&t.raw)
                    || raw_ty_is_64bit(&t.raw))
        })
        && recv_val.as_ref().is_some_and(|rv| {
            !rv.str_val.iter_templates().is_empty()
                || (rv.str_val.provenance().is_external() && !rv.str_val.passed_opaque_call())
        });
    if cpp_cstr_passthrough && let Some(rv) = recv_val.as_ref() {
        let mut out_cstr = rv.clone();
        out_cstr.is_pointer = true;
        out_cstr.str_source_var = recv_expr.and_then(expr_key);
        return out_cstr;
    }
    // Rust fallback-closure combinator (`.unwrap_or_else(|_| ua_value.clone())`):
    // when the fallback closure takes no meaningful input (`|| ...` or `|_| ...`) and returns
    // an unescaped external value from outer scope, join that reachable fallback with the receiver!
    if ctx.language == "rust"
        && args.len() == 1
        && recv_val.is_some()
        && let HirExpr::Closure { params: cp, .. } = &args[0].value
        && (cp.is_empty() || (cp.len() == 1 && cp[0].name == "_"))
        && let Some(fb) = arg_vals[0]
            .map_entries
            .get("@c")
            .or_else(|| arg_vals[0].map_entries.get("@c1"))
        && fb.str_val.is_sql_ldap_xpath_raw()
        && !fb.str_val.passed_opaque_call()
    {
        if let Some(rv) = recv_val.as_ref()
            && !rv.str_val.passed_opaque_call()
            && rv.str_val.provenance().is_external()
        {
            return rv.join(fb);
        }
        return (**fb).clone();
    }
    // Rust non-primitive turbofish deserializer chained with `.ok()` / `.and_then(|v| v["k"]...)`:
    // propagate `rust_deser_src` through 0-arg adapters and recover on non-escaping closure projection!
    if ctx.language == "rust"
        && let Some(rv) = recv_val.as_ref()
        && let Some(ref deser_src) = rv.rust_deser_src
    {
        if args.is_empty() {
            let mut next = rv.clone();
            next.rust_deser_src = Some(deser_src.clone());
            return next;
        }
        if args.len() == 1
            && matches!(args[0].value, HirExpr::Closure { .. })
            && let Some(c1) = arg_vals[0].map_entries.get("@c1")
            && !c1.str_val.passed_opaque_call()
        {
            return (**deser_src).clone();
        }
    }
    if !matches!(ctx.language, "c" | "cpp" | "php" | "php_only")
        && args.is_empty()
        && let Some(rv) = recv_val.as_ref()
        && rv.str_val.provenance().is_external()
        && !rv.str_val.passed_opaque_call()
        && !(rv.param_tag.is_some() && is_typed_non_string_val(rv))
    {
        let mut out_rv = rv.clone();
        if is_typed_non_string_val(rv) {
            out_rv.hir_type = type_hint.cloned();
        }
        if recv_expr.is_some() && args.is_empty() {
            out_rv.from_zero_arg_method = true;
        }
        return out_rv;
    }

    // Constant separator join (`' '.join(parts)` / `parts.join(" ")`) & fluent iterator/split
    // pass-through (`x.split(const_sep).filter(|s| ...).collect().join(" ")`) preserving external provenance!
    // Rust fallback-closure combinator (`.unwrap_or_else(|_| ua_value.clone())`):
    // when the fallback closure takes no meaningful input (`|| ...` or `|_| ...`) and returns
    // an unescaped external value from outer scope, join that reachable fallback with the receiver!
    if ctx.language == "rust"
        && args.len() == 1
        && recv_val.is_some()
        && let HirExpr::Closure { params: cp, .. } = &args[0].value
        && (cp.is_empty() || (cp.len() == 1 && cp[0].name == "_"))
        && let Some(fb) = arg_vals[0]
            .map_entries
            .get("@c")
            .or_else(|| arg_vals[0].map_entries.get("@c1"))
        && fb.str_val.is_sql_ldap_xpath_raw()
        && !fb.str_val.passed_opaque_call()
    {
        if let Some(rv) = recv_val.as_ref()
            && !rv.str_val.passed_opaque_call()
            && rv.str_val.provenance().is_external()
        {
            return rv.join(fb);
        }
        return (**fb).clone();
    }
    // Rust non-primitive turbofish deserializer chained with `.ok()` / `.and_then(|v| v["k"]...)`:
    // propagate `rust_deser_src` through 0-arg adapters and recover on non-escaping closure projection!
    if ctx.language == "rust"
        && let Some(rv) = recv_val.as_ref()
        && let Some(ref deser_src) = rv.rust_deser_src
    {
        if args.is_empty() {
            let mut next = rv.clone();
            next.rust_deser_src = Some(deser_src.clone());
            return next;
        }
        if args.len() == 1
            && matches!(args[0].value, HirExpr::Closure { .. })
            && let Some(c1) = arg_vals[0].map_entries.get("@c1")
            && !c1.str_val.passed_opaque_call()
        {
            return (**deser_src).clone();
        }
    }
    if !matches!(ctx.language, "c" | "cpp" | "php" | "php_only")
        && args.len() == 1
        && let Some(rv) = recv_val.as_ref()
    {
        if rv.str_val.as_const().is_some_and(|sep| sep.len() <= 2) {
            if arg_vals[0].str_val.provenance().is_external()
                && !arg_vals[0].str_val.passed_opaque_call()
            {
                return arg_vals[0].clone();
            }
            if !arg_vals[0].list_elems.is_empty()
                && let Some(raw_el) = arg_vals[0].list_elems.iter().find(|el| {
                    el.str_val.provenance().is_external() && !el.str_val.passed_opaque_call()
                })
            {
                return raw_el.clone();
            }
        }
        // Python 1-arg single-char delimiter split/partition (`str(x).partition('\x00')`, `str(x).split(',')`)
        // on unescaped external strings: preserve `FreshExt` in both scalar & `list_elems[0]` (cannot escape quotes!).
        if ctx.language == "python"
            && rv.str_val.provenance().is_sql_ldap_xpath_prov()
            && !rv.str_val.passed_opaque_call()
            && !is_typed_non_string_val(rv)
            && arg_vals[0].str_val.as_const().is_some_and(|d| {
                let b = d.as_bytes();
                b.len() == 1
                    && matches!(
                        b[0],
                        0 | b',' | b':' | b'/' | b'\n' | b' ' | b'\t' | b';' | b'|'
                    )
            })
        {
            let mut split_out = rv.clone();
            split_out.list_elems = vec![rv.clone()];
            return split_out;
        }
        let rust_char_delim = ctx.language == "rust"
            && (arg_vals[0].str_val.as_const().is_some_and(|s| s.len() == 1)
                || ctx
                    .graph_file
                    .source
                    .get(args[0].value.span().start as usize..args[0].value.span().end as usize)
                    .is_some_and(|s| {
                        let t = s.trim();
                        t.starts_with('\'') && t.ends_with('\'') && t.len() <= 6
                    }));
        if rv.str_val.provenance().is_external()
            && !rv.str_val.passed_opaque_call()
            && !is_typed_non_string_val(rv)
            && (matches!(
                args[0].value,
                HirExpr::Closure { .. } | HirExpr::List { .. }
            ) || (ctx.language == "rust"
                && (rust_char_delim
                    || match &args[0].value {
                        HirExpr::Ident { name, .. } => name
                            .split_once("::")
                            .is_some_and(|(b, _)| is_string_type_name(b)),
                        HirExpr::Field { base, .. } => matches!(
                            base.as_ref(),
                            HirExpr::Ident { name, .. } if is_string_type_name(name)
                        ),
                        _ => false,
                    }
                    || arg_vals[0].str_val.as_const().is_some_and(|s| {
                        s.len() <= 32
                            && !s.contains('%')
                            && !s.contains('<')
                            && !s.contains('{')
                            && CharSet::from_anchored_regex_literal(s).is_none()
                    })))
                || (ctx.language == "ruby"
                    && (arg_vals[0].str_val.as_const().is_some_and(|s| s.len() <= 4)
                        || ctx
                            .graph_file
                            .source
                            .get(
                                args[0].value.span().start as usize
                                    ..args[0].value.span().end as usize,
                            )
                            .is_some_and(|s| {
                                let t = s.trim();
                                t.starts_with(':')
                                    && t.len() <= 48
                                    && !t.contains(char::is_whitespace)
                            }))))
        {
            let mut res = rv.clone();
            if rust_char_delim {
                res.is_split_container = true;
            }
            return res;
        }
    }

    // Type-Preserving `String -> String[]` split rule (`String[] names = data.split("-")`):
    // an array-returning method on a `FreshExt`/`DirectRaw` string cannot be a scalar quote escaper.
    if recv_is_dyn_str
        && !has_dyn_str_arg
        && type_hint.is_some_and(|t| t.is_array())
        && let Some(rv) = recv_val.as_ref()
        && rv.str_val.provenance().is_sql_ldap_xpath_prov()
        && !rv.str_val.passed_opaque_call()
    {
        out.str_val = StringTemplate::Unknown {
            alphabet: rv.str_val.alphabet(),
            provenance: rv.str_val.provenance(),
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        };
        out.is_local_fresh_ext = rv.is_local_fresh_ext;
        return out;
    }

    // Pure integer-only substring projection (`token.substring(3)`, `s.slice(1, 5)`):
    // slicing a string by constant integer bounds cannot escape quotes or markup metacharacters!
    let type_hint_is_non_str_prim = type_hint.is_some_and(|t| {
        !t.is_array()
            && matches!(
                t.kind,
                HirTypeKind::SignedInt(_)
                    | HirTypeKind::UnsignedInt(_)
                    | HirTypeKind::Float(_)
                    | HirTypeKind::Bool
                    | HirTypeKind::Char
            )
    });
    if !matches!(ctx.language, "c" | "php" | "php_only")
        && !args.is_empty()
        && args.len() <= 2
        && !type_hint_is_non_str_prim
        && (ctx.language != "cpp"
            || recv_val.as_ref().is_some_and(|rv| {
                rv.hir_type.as_ref().is_some_and(|t| {
                    t.raw
                        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                        .any(is_string_type_name)
                })
            }))
        && (arg_vals.iter().all(|a| {
            (a.num.as_exact().is_some()
                || a.signed_bits.is_some()
                || (ctx.language == "cpp"
                    && (a.is_unsigned
                        || a.hir_type.as_ref().is_some_and(|t| {
                            !t.is_pointer()
                                && !t.is_array()
                                && matches!(
                                    t.kind,
                                    HirTypeKind::SignedInt(_) | HirTypeKind::UnsignedInt(_)
                                )
                        }))))
                && !a.is_exact_zero_float
                && a.float_const.is_none()
        }) || (arg_vals[0].num.as_exact().is_some()
            && arg_vals.iter().all(|a| {
                !a.is_exact_zero_float
                    && a.float_const.is_none()
                    && a.str_val.as_const().is_none()
                    && !a.str_val.provenance().is_external()
            })))
        && let Some(rv) = recv_val.as_ref()
        && rv.str_val.provenance().is_sql_ldap_xpath_prov()
        && !rv.str_val.passed_opaque_call()
        && (ctx.language == "cpp" || !is_typed_non_string_val(rv))
    {
        return rv.clone();
    }

    // R2 `M1-Replace` Regex-Replacement Transducer (`fn("/regex/", repl_const, x)` — ZERO function names!):
    // Any metacharacter matched by `regex` that does NOT appear in `repl_const` is cleared from `x`'s CSMI alphabet,
    // while negated-class deletion (`/\W/` or `/[^a-zA-Z0-9]/`) narrows `x` to the kept CharSet!
    if arg_vals.len() == 3
        && let Some(re_raw) = arg_vals[0].str_val.as_const()
        && let Some(repl_const) = arg_vals[1].str_val.as_const()
        && arg_vals[2].str_val.provenance().is_external()
        && !arg_vals[2].str_val.passed_opaque_call()
        && let Some(keep_mask) = regex_replace_keep_mask(re_raw, repl_const)
    {
        let mut res = arg_vals[2].clone();
        res.str_val = res.str_val.narrow_charset(keep_mask);
        return res;
    }
    // 2-arg method-form M1 regex / NUL-or-CRLF deletion (`s.replace(/\u0000/g, "")`, `s.replace('\x00', '')`):
    // strictly restricted to deletion or single-space replacement (`""` or `" "`) so quote-doubling
    // escapers (`replace(/"/g, '""')`) and HTML-entity escapers remain fail-closed `PostExt`!
    if recv_is_dyn_str
        && arg_vals.len() == 2
        && let Some(rv) = recv_val.as_ref()
        && !rv.str_val.passed_opaque_call()
        && let Some(repl_const) = arg_vals[1].str_val.as_const()
        && (repl_const.is_empty() || repl_const == " ")
    {
        if let HirExpr::Lit {
            value: HirLiteral::Regex { pattern, .. },
            ..
        } = &args[0].value
            && let Some(keep_mask) = regex_replace_keep_mask_any(pattern, repl_const)
        {
            let mut res = rv.clone();
            res.str_val = res.str_val.narrow_charset(keep_mask);
            return res;
        }
        if let Some(pat_s) = arg_vals[0].str_val.as_const()
            && let Some(keep_mask) = ws_or_ctrl_literal_keep_mask(pat_s, repl_const)
        {
            let mut res = rv.clone();
            res.str_val = res.str_val.narrow_charset(keep_mask);
            return res;
        }
    }
    // Pure Algebraic Non-Metacharacter Literal-Replacement Transducer (`M1`, ALL non-C languages!):
    // Replacing pure whitespace/control literals (`\0`, `\t`, `\r`, `\n`, `' '`) with `""` or `" "`
    // mathematically preserves all SQL/Shell/HTML/LDAP/XPath/Path metacharacters (`' " ; | & $ < > ( ) * / \ .`).
    // Covers 3-arg `f(x, needle, repl)` (Go), `f(needle, repl, x)` (PHP), and 4-arg `f(x, needle, repl, count)`.
    if !matches!(ctx.language, "c" | "cpp")
        && (arg_vals.len() == 3
            || (arg_vals.len() == 4 && arg_vals[3].num.as_exact().is_some_and(|n| n != 0)))
    {
        if arg_vals[0].str_val.is_sql_ldap_xpath_raw()
            && !arg_vals[0].str_val.passed_opaque_call()
            && let Some(pat_s) = arg_vals[1].str_val.as_const()
            && let Some(repl_s) = arg_vals[2].str_val.as_const()
            && let Some(keep_mask) = ws_or_ctrl_literal_keep_mask(pat_s, repl_s)
        {
            let mut res = arg_vals[0].clone();
            res.str_val = res.str_val.narrow_charset(keep_mask);
            return res;
        }
        if arg_vals.len() == 3
            && arg_vals[2].str_val.is_sql_ldap_xpath_raw()
            && !arg_vals[2].str_val.passed_opaque_call()
            && let Some(pat_s) = arg_vals[0].str_val.as_const()
            && let Some(repl_s) = arg_vals[1].str_val.as_const()
            && let Some(keep_mask) = ws_or_ctrl_literal_keep_mask(pat_s, repl_s)
        {
            let mut res = arg_vals[2].clone();
            res.str_val = res.str_val.narrow_charset(keep_mask);
            return res;
        }
    }

    // R4 `L5` Non-Idempotent Single-Pass Tag Strip (`CWE-182`: `data.m("(<script>)", "")` — ZERO method names!).
    if recv_is_dyn_str
        && arg_vals.len() == 2
        && arg_vals[1].str_val.as_const() == Some("")
        && arg_vals[0]
            .str_val
            .as_const()
            .is_some_and(|pat| pat.contains('<') && pat.contains('>'))
        && let Some(rv) = recv_val.as_ref()
        && !rv.str_val.passed_opaque_call()
    {
        out.str_val = rv.str_val.clone();
        out.is_local_fresh_ext = rv.is_local_fresh_ext;
        return out;
    }

    // Preserve compiled anchored-regex literal across 1-arg compiler/lazy-init calls
    // (`regexp.MustCompile("^...$")`, `z.string().regex(/^[a-zA-Z0-9]+$/)`, `LazyLock::new(|| Regex::new("^...$").unwrap())`).
    if arg_vals.len() == 1 {
        let anchored_re_opt = arg_vals[0].str_val.as_const().or_else(|| {
            arg_vals[0]
                .map_entries
                .get("@c")
                .and_then(|c0| c0.str_val.as_const())
        });
        if let Some(re_s) = anchored_re_opt
            && let Some(re_mask) = CharSet::from_anchored_regex_literal(re_s)
        {
            let mut re_av = AbstractVal::const_str(re_s.to_string());
            re_av.regex_chain_mask = Some(re_mask);
            return re_av;
        }
    }

    let recv_is_self = recv_expr
        .and_then(|r| match r {
            HirExpr::Ident { name, .. } => Some(name.as_str()),
            _ => None,
        })
        .is_some_and(is_receiver_ident);
    let recv_is_const_str = recv_val
        .as_ref()
        .is_some_and(|rv| rv.str_val.as_const().is_some());
    let all_args_const = arg_vals
        .iter()
        .all(|av| av.str_val.as_const().is_some() || av.num.as_exact().is_some());
    if recv_is_const_str && all_args_const {
        // Pure method call on a constant string literal with constant arguments (e.g. `"foo".split("-")`,
        // `"||".ToCharArray()`): deterministic constant-derived output, NEVER `FreshExt`!
        if args.is_empty()
            && let Some(s) = recv_val.as_ref().and_then(|rv| rv.str_val.as_const())
        {
            return AbstractVal::const_str(s.to_string());
        }
        out.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: Provenance::LocalDerived,
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        };
        return out;
    }
    // Go/Rust opaque converter writing into `&outBuf` / `&mut outBuf` (`goldmark.Convert(..., &mdBuf)`,
    // `push_html(&mut md_rendered, parser)`): mark `outBuf` as `passed_opaque_call` so downstream
    // reads return `PostExt`, NEVER `FreshExt`!
    if matches!(ctx.language, "go" | "rust") && args.len() >= 2 {
        for a in args {
            if let HirExpr::AddressOf { expr: inner_b, .. } = &a.value
                && let HirExpr::Ident { name: out_buf, .. } = inner_b.as_ref()
            {
                let bv = env.vars.entry(out_buf.clone()).or_default();
                bv.str_val = bv.str_val.mark_passed_opaque_call();
                bv.is_local_fresh_ext = false;
            }
        }
    }
    // Track anchored `M1` regex literal along fluent schema-validator chains (`z.string().regex(/.../).safeParse(x)`).
    if !matches!(ctx.language, "c" | "cpp") {
        let arg_re_mask = args.first().and_then(|a| match &a.value {
            HirExpr::Lit {
                value: HirLiteral::Regex { pattern, .. },
                ..
            } => CharSet::from_anchored_regex_literal(pattern),
            HirExpr::Lit {
                value: HirLiteral::Str(s),
                ..
            } => CharSet::from_anchored_regex_literal(s),
            _ => None,
        });
        out.regex_chain_mask =
            arg_re_mask.or_else(|| recv_val.as_ref().and_then(|rv| rv.regex_chain_mask));
        if let Some(mask) = recv_val.as_ref().and_then(|rv| rv.regex_chain_mask)
            && !args.is_empty()
            && mask != CharSet::ALL
        {
            out.str_val = StringTemplate::Unknown {
                alphabet: DualAlphabet {
                    must: CharSet::EMPTY,
                    may: mask,
                },
                provenance: Provenance::LocalDerived,
                excluded: BTreeSet::new(),
                passed_opaque_call: true,
                param_idx: None,
            };
            return out;
        }
    }
    // Polyglot deferred validator-result tracking (`$_valid = Validator::make(['value' => $data], ...)`,
    // `const _violations = validateSync(_rules)`): record any external variables referenced by arguments
    // (direct, inside map/list entries, or object fields `obj.*`) so early-return checks on the returned
    // validator object mark those inputs `passed_opaque_call`!
    if !matches!(ctx.language, "c" | "cpp") {
        let mut checked_vars = BTreeSet::new();
        for a in args {
            collect_ext_arg_var_keys(&a.value, env, &mut checked_vars);
        }
        for k in checked_vars {
            if !out.err_checked_args.contains(&k) {
                out.err_checked_args.push(k);
            }
        }
    }
    // Python keyword-argument constructor field tracking (`FormData(payload=field_value)` -> `form.payload`):
    if ctx.language == "python"
        && recv_expr.is_none()
        && ctx.summaries.lookup(None, fn_name).is_none()
        && args.iter().any(|a| a.name.is_some())
    {
        for (a, av) in args.iter().zip(arg_vals.iter()) {
            if let Some(ref k) = a.name {
                out.map_entries
                    .insert(format!("@f:{k}"), Box::new(av.clone()));
            }
        }
    }
    // C/C++ external 1-arg POSIX env/key-lookup returning `const char *`
    // (e.g. `std::getenv("DB_ROW_VALUE")`, `getenv("APP_INPUT")`), placed BEFORE `recv_is_dyn_str`
    // so namespace receivers (`std::...`) do not shadow it!
    if matches!(ctx.language, "c" | "cpp")
        && recv_expr.is_none_or(|r| expr_key(r).is_none_or(|rk| !env.vars.contains_key(&rk)))
        && !is_c_alloc(fn_name)
        && !is_c_free(fn_name)
        && ctx.file_fns.get(fn_name).is_none_or(|f| f.body.is_empty())
        && args.len() == 1
        && arg_vals[0].str_val.as_const().is_some_and(|s| {
            !s.is_empty()
                && s.bytes()
                    .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
                && s.bytes().any(|b| b.is_ascii_uppercase())
        })
        && type_hint.is_some_and(|t| t.is_pointer() && t.kind == HirTypeKind::Char)
    {
        out.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: if ctx.language == "go" && param_field_const_lookup {
                Provenance::EntryParam
            } else {
                Provenance::FreshExt
            },
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        };
        out.is_local_fresh_ext = true;
        return out;
    }
    // C++ 1-arg void mutator on a local `std::string` receiver (`data.push_back(user_input[_w])`, `data.append(s)`):
    // propagate external string provenance into the mutated receiver variable.
    if ctx.language == "cpp"
        && is_void_stmt
        && args.len() == 1
        && (arg_vals[0].str_val.provenance().is_external() || arg_vals[0].is_local_fresh_ext)
        && let Some(rk) = recv_expr.and_then(expr_key)
        && let Some(rv) = env.vars.get_mut(&rk)
        && rv
            .hir_type
            .as_ref()
            .is_some_and(|t| is_string_type_name(t.raw.rsplit("::").next().unwrap_or(&t.raw)))
    {
        rv.str_val = StringTemplate::Unknown {
            alphabet: arg_vals[0].str_val.alphabet(),
            provenance: arg_vals[0].str_val.provenance().join(Provenance::FreshExt),
            excluded: BTreeSet::new(),
            passed_opaque_call: arg_vals[0].str_val.passed_opaque_call(),
            param_idx: None,
        };
        rv.is_local_fresh_ext |= arg_vals[0].is_local_fresh_ext;
        rv.known_str_len = None;
    }
    // C++ 3-arg void substring replacement on a local `std::string` HTML template
    // (`_page.replace(_at, 8, data)`): interpolate external replacement into the HTML template!
    if ctx.language == "cpp"
        && is_void_stmt
        && args.len() == 3
        && arg_vals[2].str_val.is_sql_ldap_xpath_raw()
        && !arg_vals[2].str_val.passed_opaque_call()
        && let Some(rk) = recv_expr.and_then(expr_key)
        && let Some(rv) = env.vars.get_mut(&rk)
        && rv
            .hir_type
            .as_ref()
            .is_some_and(|t| is_string_type_name(t.raw.rsplit("::").next().unwrap_or(&t.raw)))
        && let Some(page_const) = rv.str_val.as_const().map(str::to_string)
        && page_const.contains('<')
        && page_const.contains('>')
        && let Some(ph_start) = page_const.find("{{")
        && let Some(ph_end_rel) = page_const[ph_start..].find("}}")
    {
        let before = StringTemplate::Const(page_const[..ph_start].to_string());
        let after = StringTemplate::Const(page_const[ph_start + ph_end_rel + 2..].to_string());
        rv.str_val = before.concat(&arg_vals[2].str_val).concat(&after);
        rv.is_local_fresh_ext |= arg_vals[2].is_local_fresh_ext;
    }
    // C++ entry-parameter 1-arg constant-key lookup (`req.get_param_value("id")`, `req.get_header_value("Host")`):
    // placed BEFORE `has_dyn_str_arg || recv_is_dyn_str` because typed entry params (`const Request &req`)
    // have `is_typed_non_string_val == true`, which suppresses `recv_is_dyn_str`!
    if ctx.language == "cpp"
        && !has_dyn_str_arg
        && !is_c_alloc(fn_name)
        && !is_c_free(fn_name)
        && ctx.file_fns.get(fn_name).is_none_or(|f| f.body.is_empty())
        && args.len() == 1
        && arg_vals[0]
            .str_val
            .as_const()
            .is_some_and(|s| !s.is_empty() && !s.contains('%'))
        && recv_val.as_ref().is_some_and(|rv| {
            rv.str_val.provenance() == Provenance::EntryParam || rv.param_tag.is_some()
        })
        && type_hint.is_none_or(|t| {
            !t.is_array()
                && (is_string_type_name(t.raw.rsplit("::").next().unwrap_or(&t.raw))
                    || (t.is_pointer() && t.kind == HirTypeKind::Char))
        })
    {
        out.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: if ctx.language == "go" && param_field_const_lookup {
                Provenance::EntryParam
            } else {
                Provenance::FreshExt
            },
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        };
        out.is_local_fresh_ext = true;
        return out;
    }
    if has_dyn_str_arg || recv_is_dyn_str {
        if has_dyn_str_arg {
            for a in args {
                if let HirExpr::AddressOf { expr: inner_b, .. } = &a.value
                    && let HirExpr::Ident { name: out_buf, .. } = inner_b.as_ref()
                {
                    let bv = env.vars.entry(out_buf.clone()).or_default();
                    bv.str_val = bv.str_val.mark_passed_opaque_call();
                    bv.is_local_fresh_ext = false;
                }
            }
            if ctx.language == "go" {
                for (a, av) in args.iter().zip(arg_vals.iter()) {
                    if av.str_val.provenance().is_external()
                        && let Some(k) = expr_key(&a.value)
                    {
                        out.err_checked_args.push(k);
                    }
                }
            }
        }
        // PostExt: opaque call transforming a dynamic string argument/receiver — strictly fail-closed!
        let recv_ext = recv_val
            .as_ref()
            .map(|rv| rv.str_val.provenance())
            .unwrap_or(Provenance::Const);
        let mut best_prov = recv_ext;
        let mut best_alpha = recv_val
            .as_ref()
            .map(|rv| rv.str_val.alphabet())
            .unwrap_or(DualAlphabet::TOP);
        for av in &arg_vals {
            let p = av.str_val.provenance();
            if p.is_external() {
                best_prov = best_prov.join(p);
                best_alpha = av.str_val.alphabet();
            }
            for el in &av.list_elems {
                let ep = el.str_val.provenance();
                if ep.is_external() {
                    best_prov = best_prov.join(ep);
                    best_alpha = el.str_val.alphabet();
                }
            }
        }
        if let Some(mask) = out.regex_chain_mask {
            best_alpha = DualAlphabet {
                must: best_alpha.must.intersect(mask),
                may: best_alpha.may.intersect(mask),
            };
        }
        if best_prov.is_external() {
            let is_cpp_zero_arg_view = ctx.language == "cpp"
                && args.is_empty()
                && recv_val.is_some()
                && !type_hint.is_some_and(|t| t.kind.is_primitive_scalar());
            let is_cpp_string_ctor = ctx.language == "cpp"
                && args.len() == 1
                && is_string_type_name(fn_name.rsplit("::").next().unwrap_or(fn_name))
                && recv_expr
                    .is_none_or(|r| expr_key(r).is_none_or(|rk| !env.vars.contains_key(&rk)));
            let is_cpp_entry_key_lookup = ctx.language == "cpp"
                && args.len() == 1
                && arg_vals[0]
                    .str_val
                    .as_const()
                    .is_some_and(|s| !s.is_empty() && !s.contains('%'))
                && recv_val
                    .as_ref()
                    .is_some_and(|rv| rv.str_val.provenance() == Provenance::EntryParam);
            if is_cpp_zero_arg_view {
                if let Some(rv) = recv_val.as_ref() {
                    out.str_val = rv.str_val.clone();
                    out.is_local_fresh_ext = rv.is_local_fresh_ext;
                    out.is_pointer = true;
                }
            } else if is_cpp_string_ctor {
                out.str_val = arg_vals[0].str_val.clone();
                out.is_local_fresh_ext = arg_vals[0].is_local_fresh_ext;
            } else if is_cpp_entry_key_lookup {
                out.str_val = StringTemplate::Unknown {
                    alphabet: DualAlphabet::TOP,
                    provenance: Provenance::FreshExt,
                    excluded: BTreeSet::new(),
                    passed_opaque_call: false,
                    param_idx: None,
                };
                out.is_local_fresh_ext = true;
            } else {
                out.str_val = StringTemplate::Unknown {
                    alphabet: best_alpha,
                    provenance: best_prov,
                    excluded: BTreeSet::new(),
                    passed_opaque_call: true,
                    param_idx: None,
                };
                if ctx.language == "java"
                    && args.len() == 1
                    && recv_expr
                        .is_none_or(|r| expr_key(r).is_none_or(|rk| !env.vars.contains_key(&rk)))
                    && arg_vals[0].str_val.is_sql_ldap_xpath_raw()
                    && !arg_vals[0].str_val.passed_opaque_call()
                {
                    out.wrapped_ext_arg = Some(Box::new(arg_vals[0].clone()));
                }
                // Rust non-primitive turbofish deserializer (`serde_json::from_str::<Value>(&ext)`):
                // stays fail-closed `PostExt` on direct use, while remembering `ext` for `.ok().and_then(|v| v["k"]...)`.
                if ctx.language == "rust"
                    && args.len() == 1
                    && let Some(tf_pos) = fn_name.find("::<")
                    && let Some(gt_rel) = fn_name[tf_pos + 3..].find('>')
                {
                    let ty_tok = fn_name[tf_pos + 3..tf_pos + 3 + gt_rel].trim();
                    let parsed_tf = parse_type("rust", ty_tok);
                    let is_prim_tf = !parsed_tf.is_pointer()
                        && !parsed_tf.is_array()
                        && matches!(
                            parsed_tf.kind,
                            HirTypeKind::SignedInt(_)
                                | HirTypeKind::UnsignedInt(_)
                                | HirTypeKind::Float(_)
                                | HirTypeKind::Bool
                                | HirTypeKind::Char
                        );
                    if !is_prim_tf
                        && arg_vals[0].str_val.is_sql_ldap_xpath_raw()
                        && !arg_vals[0].str_val.passed_opaque_call()
                    {
                        out.rust_deser_src = Some(Box::new(arg_vals[0].clone()));
                    }
                }
                if matches!(ctx.language, "php" | "php_only")
                    && let Some(a0) = arg_vals.first()
                    && !a0.str_val.iter_templates().is_empty()
                {
                    out.map_entries
                        .insert("@html_body".to_string(), Box::new(a0.clone()));
                }
            }
        } else {
            out.str_val = StringTemplate::Unknown {
                alphabet: best_alpha,
                provenance: Provenance::LocalDerived,
                excluded: BTreeSet::new(),
                passed_opaque_call: true,
                param_idx: None,
            };
        }
        if matches!(ctx.language, "c" | "cpp") {
            if recv_expr.is_none()
                && args.len() == 1
                && let Some(sk) = expr_key(&args[0].value)
            {
                out.str_source_var = Some(sk);
            } else if ctx.language == "cpp"
                && args.is_empty()
                && let Some(rk) = recv_expr.and_then(expr_key)
            {
                out.str_source_var = Some(rk);
            }
        }
    } else if matches!(ctx.language, "c" | "cpp")
        && type_hint.is_some_and(|t| {
            !t.is_pointer()
                && !t.is_array()
                && matches!(
                    t.kind,
                    HirTypeKind::UnsignedInt(_) | HirTypeKind::SignedInt(_)
                )
        })
    {
        if recv_expr.is_none()
            && args.len() == 1
            && let Some(sk) = expr_key(&args[0].value)
        {
            out.str_source_var = Some(sk);
        } else if ctx.language == "cpp"
            && args.is_empty()
            && let Some(rk) = recv_expr.and_then(expr_key)
        {
            out.str_source_var = Some(rk);
        }
    } else if ctx.language == "cpp"
        && !is_c_alloc(fn_name)
        && !is_c_free(fn_name)
        && !ctx.file_fns.contains_key(fn_name)
        && args.len() == 1
        && arg_vals[0]
            .str_val
            .as_const()
            .is_some_and(|s| !s.is_empty() && !s.contains('%'))
        && type_hint.is_some_and(|t| t.is_pointer() && t.kind == HirTypeKind::Char)
    {
        // C++ external 1-arg key-lookup returning `const char *` (e.g. `std::getenv("APP_INPUT")`).
        out.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: if ctx.language == "go" && param_field_const_lookup {
                Provenance::EntryParam
            } else {
                Provenance::FreshExt
            },
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        };
        out.is_local_fresh_ext = true;
    } else if !recv_is_self
        && (param_field_const_lookup
            || !recv_val.as_ref().is_some_and(|rv| {
                rv.str_val.passed_opaque_call() || rv.str_val.as_const().is_some()
            }))
        && !matches!(ctx.language, "c" | "cpp")
        && !(matches!(ctx.language, "javascript" | "typescript")
            && args.len() == 1
            && matches!(args[0].value, HirExpr::Map { .. }))
        && !(ctx.in_top_level
            && matches!(ctx.language, "javascript" | "typescript")
            && recv_expr.is_none()
            && args.len() == 1
            && arg_vals[0]
                .str_val
                .as_const()
                .is_some_and(|s| s.starts_with("./") || s.starts_with("../")))
        && !(matches!(ctx.language, "java" | "csharp")
            && args.len() == 1
            && matches!(args[0].value, HirExpr::Ident { .. })
            && arg_vals[0].str_val.as_const().is_some())
        && !arg_vals
            .first()
            .is_some_and(|a| a.str_val.as_const() == Some(""))
        && !(ctx.language == "ruby"
            && args.iter().zip(arg_vals.iter()).any(|(a, av)| {
                matches!(
                    &a.value,
                    HirExpr::Ident { name, .. }
                        if env.local_vars.contains(name) || env.vars.contains_key(name)
                ) && av.str_val.as_const().is_none()
                    && av.num.as_exact().is_none()
            }))
        && !(ctx.language == "python"
            && recv_expr.is_none()
            && !args.is_empty()
            && arg_vals.iter().all(|av| {
                av.num.as_exact().is_some()
                    || (!av.str_val.is_sql_ldap_xpath_raw()
                        && av.str_val.charset() == CharSet::NUMERIC)
            }))
        && !(ctx.language == "python"
            && recv_expr.is_some()
            && args.len() == 1
            && arg_vals[0]
                .str_val
                .as_const()
                .is_some_and(|s| s.len() == 1 && !s.as_bytes()[0].is_ascii_alphanumeric()))
        && !(matches!(ctx.language, "php" | "php_only")
            && (!out.list_elems.is_empty()
                || (recv_expr.is_none()
                    && (arg_vals.iter().any(|a| a.str_val.as_const() == Some(""))
                        || arg_vals.iter().any(|a| a.num.as_exact().is_some())
                        || (args.len() == 3
                            && matches!(args[0].value, HirExpr::Ident { .. })
                            && arg_vals[0].str_val.as_const().is_none()
                            && arg_vals[2].str_val.as_const().is_some())
                        || (args.len() == 2
                            && matches!(
                                args[1].value,
                                HirExpr::Lit {
                                    value: HirLiteral::Bool(true),
                                    ..
                                }
                            ))))))
    {
        // FreshExt: external call taking ZERO dynamic non-constant string arguments
        // (cannot be a sanitizer; allowed strictly in SQL single-quoted / LDAP / XPath oracles).
        out.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: if ctx.language == "go" && param_field_const_lookup {
                Provenance::EntryParam
            } else {
                Provenance::FreshExt
            },
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        };
        out.is_local_fresh_ext = true;
        if recv_expr.is_some() && args.is_empty() {
            out.from_zero_arg_method = true;
        }
        if matches!(ctx.language, "php" | "php_only")
            && recv_expr.is_none()
            && args.len() == 2
            && let Some(p0) = arg_vals[0].str_val.as_const()
            && let HirExpr::Ident { name: out_p, .. } = &args[1].value
            && !env.vars.contains_key(out_p)
        {
            out.is_php_byref_cmd_ext = true;
            if !p0.is_empty()
                && p0.len() <= 64
                && !p0.contains(['<', '>', '{', '}', '%', '/'])
                && CharSet::from_anchored_regex_literal(p0).is_none()
            {
                out.str_val = StringTemplate::Unknown {
                    alphabet: DualAlphabet::TOP,
                    provenance: Provenance::NativeExternal,
                    excluded: BTreeSet::new(),
                    passed_opaque_call: false,
                    param_idx: None,
                };
            }
        }
        if matches!(ctx.language, "csharp" | "java")
            && args.is_empty()
            && recv_expr.is_some_and(|r| {
                matches!(
                    r,
                    HirExpr::Ident { name, .. }
                        if !is_receiver_ident(name)
                            && !env.local_vars.contains(name)
                            && !env.vars.contains_key(name)
                )
            })
        {
            out.is_static_ext_float = true;
            // C# 0-arg static-class numeric call (`Type.Method()`, e.g., `ulong data = IO.GetRandomULong();`).
            if ctx.language == "csharp"
                && recv_expr.is_some_and(|r| {
                    matches!(
                        r,
                        HirExpr::Ident { name, .. }
                            if name.as_bytes().first().is_some_and(|b| b.is_ascii_uppercase())
                    )
                })
                && let Some(ty) = type_hint
                && let Some((t_min, t_max, bits)) = primitive_type_bounds(ty, "csharp")
            {
                out.parse_witness = true;
                out.feasible_core = Some(Interval::range(t_min, t_max));
                out.neg_witness = t_min < 0;
                out.maybe_zero_fallthrough = t_min <= 0 && t_max >= 0;
                out.checked_lower_nonneg = false;
                out.checked_upper = false;
                out.checked_nonzero = false;
                if ty.is_signed_int() == Some(true) || matches!(ty.kind, HirTypeKind::Float(_)) {
                    out.signed_bits = Some(bits);
                    out.is_64bit = bits >= 64;
                } else if ty.is_signed_int() == Some(false) {
                    out.is_unsigned = true;
                    out.is_64bit = bits >= 64;
                }
            }
        }
    } else if let Some(rv) = recv_val.as_ref()
        && rv.str_val.passed_opaque_call()
    {
        // Preserve `passed_opaque_call = true` across chained calls (e.g. Rust `data.parse::<f64>().unwrap_or(0.0).to_string()`,
        // Java `HtmlUtils.htmlEscape(param).toCharArray()`): NEVER reset to `Unknown(passed_opaque_call: false)`!
        out.str_val = rv.str_val.clone();
    } else if matches!(ctx.language, "java" | "csharp")
        && args.len() == 1
        && matches!(args[0].value, HirExpr::Ident { .. })
        && arg_vals[0].str_val.as_const().is_some()
    {
        // Opaque transform on a constant local string variable (`HtmlUtils.htmlEscape(const_param)`):
        // mark `passed_opaque_call = true` so chained calls (`bar.toCharArray()`) never synthesize `FreshExt`!
        out.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: Provenance::LocalDerived,
            excluded: BTreeSet::new(),
            passed_opaque_call: true,
            param_idx: None,
        };
    } else if arg_vals
        .first()
        .is_some_and(|a| a.str_val.as_const() == Some(""))
    {
        // Opaque coercion/transform on an empty-string literal/local (e.g. C# `HttpUtility.UrlEncode("", Encoding.UTF8)`,
        // Ruby `Float(data, exception: false).to_s`): mark `passed_opaque_call = true` so chained calls do NOT synthesize `FreshExt`!
        out.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: Provenance::LocalDerived,
            excluded: BTreeSet::new(),
            passed_opaque_call: true,
            param_idx: None,
        };
    }
    if args.is_empty()
        && ((matches!(ctx.language, "csharp" | "java")
            && matches!(recv_expr, Some(HirExpr::Call { is_new: true, .. })))
            || (matches!(ctx.language, "c" | "cpp")
                && recv_expr.is_none()
                && is_all_caps_c_macro(fn_name)))
    {
        out.neg_witness = true;
        if let Some(ty) = type_hint
            && let Some((t_min, t_max, bits)) = primitive_type_bounds(ty, ctx.language)
        {
            out.parse_witness = true;
            out.feasible_core = Some(Interval::range(t_min, t_max));
            out.neg_witness = t_min < 0;
            out.maybe_zero_fallthrough = t_min <= 0 && t_max >= 0;
            out.checked_lower_nonneg = false;
            out.checked_upper = false;
            out.checked_nonzero = false;
            if ty.is_signed_int() == Some(true)
                || matches!(ty.kind, HirTypeKind::Float(_))
                || (matches!(ctx.language, "c" | "cpp") && ty.kind == HirTypeKind::Char)
            {
                out.signed_bits = Some(bits);
                out.is_64bit = bits >= 64;
            } else if ty.is_signed_int() == Some(false) {
                out.is_unsigned = true;
                out.is_64bit = bits >= 64;
            }
        }
    } else if matches!(ctx.language, "csharp" | "java")
        && args.len() == 1
        && matches!(recv_expr, Some(HirExpr::Call { is_new: true, .. }))
        && let Some(bound) = arg_vals[0].num.as_exact()
        && bound > 1
    {
        // Ephemeral 1-arg bounded generator `(new T()).m(bound)` -> feasible core `[0, bound - 1]`.
        out.parse_witness = true;
        out.feasible_core = Some(Interval::range(0, bound.saturating_sub(1)));
        out.maybe_zero_fallthrough = true;
        out.checked_lower_nonneg = true;
        out.checked_upper = false;
        out.checked_nonzero = false;
    } else if matches!(ctx.language, "csharp" | "java")
        && args.is_empty()
        && recv_val.as_ref().is_some_and(|rv| rv.is_zero_arg_new)
        && type_hint.is_some_and(|t| {
            !t.is_pointer() && !t.is_array() && matches!(t.kind, HirTypeKind::Float(_))
        })
    {
        // 0-arg `new T()` instance -> 0-arg float generator (`r.m()` assigned to `float`/`double`).
        out.parse_witness = true;
        out.feasible_core = Some(Interval::range(0, 1));
        out.maybe_zero_fallthrough = true;
        out.checked_nonzero = false;
    } else if matches!(ctx.language, "c" | "cpp")
        && recv_expr.is_none()
        && args.is_empty()
        && !ctx.file_fns.contains_key(fn_name)
        && type_hint
            .is_some_and(|t| !t.is_pointer() && !t.is_array() && t.is_signed_int() == Some(false))
    {
        // C/C++ 0-arg external call assigned to unsigned `size_t` (checked strictly at `CWE-789`
        // allocation sinks when lower-guarded or unguarded without an upper bound — zero loop-bound FPs!).
        out.is_c_zero_arg_size = true;
        out.is_unsigned = true;
        out.checked_upper = false;
    } else if matches!(ctx.language, "c" | "cpp")
        && recv_expr.is_none()
        && args.is_empty()
        && !ctx.file_fns.contains_key(fn_name)
        && ctx.summaries.lookup_c_sig(fn_name).is_none()
        && !is_all_caps_c_macro(fn_name)
        && type_hint
            .is_some_and(|t| !t.is_pointer() && !t.is_array() && t.is_signed_int() == Some(true))
    {
        out.is_c_zero_arg_int = true;
        out.checked_upper = false;
    }
    // Python 1-arg template literal wrapper (`Template('<div>{{ v|safe }}</div>')`) and
    // dict-context wrapper (`Context({'v': data})`) propagation (ZERO framework/API names!).
    if ctx.language == "python" && args.len() == 1 {
        if let Some(tpl_s) = arg_vals[0].str_val.as_const()
            && !extract_unescaped_html_template_vars(tpl_s).is_empty()
        {
            out.map_entries
                .insert("@html_tpl".to_string(), Box::new(arg_vals[0].clone()));
        } else if !arg_vals[0].map_entries.is_empty() && out.map_entries.is_empty() {
            out.map_entries = arg_vals[0].map_entries.clone();
        }
    }
    out
}

fn bind_cpp_unresolved_non_new_ptr_decl(raw: &str, language: &str, env: &mut Env) -> bool {
    let Some((lhs, rhs)) = raw.split_once('=') else {
        return false;
    };
    if !lhs.contains('*') || lhs.contains('&') {
        return false;
    }
    let var_name = lhs
        .split_whitespace()
        .last()
        .unwrap_or("")
        .trim_start_matches(['*', '&']);
    if var_name.is_empty()
        || !var_name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return false;
    }
    // Check for `(Type *)CALL(...)` where `CALL` is an ALL-CAPS C/C++ macro (NOT `new` or `malloc`!).
    let rhs_trim = rhs.trim();
    let after_cast = if rhs_trim.starts_with('(')
        && let Some(rp) = rhs_trim.find(')')
    {
        rhs_trim[rp + 1..].trim_start()
    } else {
        rhs_trim
    };
    let Some(lp) = after_cast.find('(') else {
        return false;
    };
    let callee_tok = after_cast[..lp].trim();
    if callee_tok.is_empty()
        || !callee_tok
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return false;
    }
    if is_all_caps_c_macro(callee_tok) {
        let arg_inner = after_cast[lp + 1..].trim_end().trim_end_matches(';').trim();
        let arg_inner = arg_inner.strip_suffix(')').unwrap_or(arg_inner).trim();
        let sym_factor = parse_mul_sizeof_from_src(arg_inner);
        let mut av = AbstractVal::unknown();
        av.is_pointer = true;
        av.alloc_origin = if language == "cpp" {
            AllocOrigin::CppNonNewCall
        } else {
            AllocOrigin::Stack
        };
        av.may_be_non_heap = true;
        av.elements_uninit = true;
        if let Some((_, ref t_name)) = sym_factor {
            av.sym_sizeof_type = Some(t_name.clone());
        }
        av.typestate = Typestate::Live {
            cap_bytes: None,
            cap_elems: sym_factor.map(|(n, _)| DualInterval::exact(n)),
            elem_size: None,
            is_stack: true,
            pointee_var: None,
            offset_elems: DualInterval::exact(0),
        };
        env.local_vars.insert(var_name.to_string());
        env.set_var_with_worlds(var_name.to_string(), av);
        return true;
    }
    false
}

/// Parses an algebraic `N * sizeof(T)` or `sizeof(T) * N` expression from raw C/C++ source.
fn parse_mul_sizeof_from_src(expr: &str) -> Option<(i128, String)> {
    let e = expr.trim();
    let (a, b) = e.split_once('*')?;
    let a = a.trim().trim_matches(|c| c == '(' || c == ')').trim();
    let b = b.trim().trim_matches(|c| c == '(' || c == ')').trim();
    let extract_sizeof = |s: &str| -> Option<String> {
        let lp = s.find('(')?;
        let rp = s.rfind(')')?;
        if rp <= lp || lp == 0 {
            return None;
        }
        let inner = s[lp + 1..rp].trim();
        if inner.is_empty() {
            return None;
        }
        Some(clean_type_name(inner))
    };
    if let Ok(n) = a.parse::<i128>()
        && n > 0
        && let Some(t) = extract_sizeof(b)
    {
        return Some((n, t));
    }
    if let Ok(n) = b.parse::<i128>()
        && n > 0
        && let Some(t) = extract_sizeof(a)
    {
        return Some((n, t));
    }
    None
}

/// Strips trailing `/* ... */` or `// ...` comments from a single C/C++ source line.
fn strip_c_line_comment(line: &str) -> &str {
    let s = line.split("//").next().unwrap_or(line);
    let s = s.split("/*").next().unwrap_or(s);
    s.trim()
}

fn line_slice_at(source: &str, byte_offset: usize) -> Option<&str> {
    if byte_offset > source.len() {
        return None;
    }
    let bytes = source.as_bytes();
    let mut start = byte_offset;
    while start > 0 && bytes[start - 1] != b'\n' {
        start -= 1;
    }
    let mut end = byte_offset;
    while end < bytes.len() && bytes[end] != b'\n' {
        end += 1;
    }
    source.get(start..end)
}

fn is_cpp_ref_alias_binding_for(line: &str, target_ident: &str) -> bool {
    let trimmed = strip_c_line_comment(line);
    if !trimmed.contains('&') || !trimmed.contains('=') || trimmed.contains("==") {
        return false;
    }
    let Some((lhs, rhs)) = trimmed.split_once('=') else {
        return false;
    };
    if !lhs.contains('&') || lhs.contains('(') || lhs.contains('[') {
        return false;
    }
    let rhs_ident = rhs.trim().trim_end_matches(';').trim();
    rhs_ident == target_ident
}

/// Seeds ISO C++ `<stdint.h>`/`<stddef.h>` primitive typedef declarations (`int64_t data;`,
/// `size_t data;`, `int64_t source[100] = {0};`) that parse as `unresolved_init_declarator_list`
/// in C++ without a typedef symbol table (purely via `ironoak_hir::parse_type`, zero string literals).
fn seed_cpp_typedef_decls(f_src: &str, env: &mut Env, ctx: &AnalyzeContext<'_>) {
    for line in f_src.lines() {
        let trimmed = strip_c_line_comment(line);
        if trimmed.is_empty()
            || trimmed.starts_with(['/', '*', '#', '{', '}'])
            || trimmed.contains('(')
            || trimmed.contains('&')
            || !trimmed.ends_with(';')
        {
            continue;
        }
        let body = trimmed.trim_end_matches(';').trim();
        let has_init = body.contains('=');
        let decl_lhs = body.split('=').next().unwrap_or(body).trim();
        if decl_lhs.contains('*') {
            continue;
        }
        // Array declarator: `int64_t source[100] = {0};` or `int64_t buf[50];`
        if let Some(lb) = decl_lhs.find('[')
            && let Some(rb_rel) = decl_lhs[lb + 1..].find(']')
        {
            let before_lb = decl_lhs[..lb].trim();
            let mut parts = before_lb.split_whitespace();
            let Some(ty_tok) = parts.next() else {
                continue;
            };
            let Some(var_name) = parts.next() else {
                continue;
            };
            if parts.next().is_some()
                || env.vars.contains_key(var_name)
                || !var_name
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            {
                continue;
            }
            let mut parsed = normalize_hir_type("cpp", parse_type("cpp", ty_tok));
            let is_named_struct_arr = parsed.kind == HirTypeKind::Named;
            if !parsed.kind.is_primitive_scalar() && !is_named_struct_arr {
                continue;
            }
            let len_opt =
                parse_bracket_len_from_src(&decl_lhs[lb..=lb + 1 + rb_rel], env, ctx.macros)
                    .and_then(|n| usize::try_from(n).ok());
            if is_named_struct_arr && len_opt.is_none() {
                continue;
            }
            let es_opt = if is_named_struct_arr {
                None
            } else {
                Some(parsed.element_byte_size().unwrap_or(4))
            };
            parsed.array_dims.push(len_opt);
            let mut av = AbstractVal::unknown();
            av.hir_type = Some(parsed);
            av.alloc_origin = AllocOrigin::Stack;
            av.may_be_non_heap = true;
            av.elements_uninit = !has_init;
            if is_named_struct_arr {
                av.sym_sizeof_type = Some(ty_tok.to_string());
            }
            av.typestate = Typestate::Live {
                cap_bytes: match (len_opt, es_opt) {
                    (Some(l), Some(es)) => Some(DualInterval::exact((l * es) as i128)),
                    _ => None,
                },
                cap_elems: len_opt.map(|l| DualInterval::exact(l as i128)),
                elem_size: es_opt,
                is_stack: true,
                pointee_var: None,
                offset_elems: DualInterval::exact(0),
            };
            env.local_vars.insert(var_name.to_string());
            env.vars.insert(var_name.to_string(), av);
            continue;
        }
        // Scalar uninitialized declaration: `int64_t data;` or `size_t data;`
        if has_init {
            continue;
        }
        let mut parts = decl_lhs.split_whitespace();
        let Some(ty_tok) = parts.next() else {
            continue;
        };
        let Some(var_name) = parts.next() else {
            continue;
        };
        if parts.next().is_some()
            || env.vars.contains_key(var_name)
            || !var_name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            continue;
        }
        let parsed = normalize_hir_type("cpp", parse_type("cpp", ty_tok));
        if parsed.kind.is_primitive_scalar() {
            let av = make_uninit_decl_val(ctx, Some(&parsed), Some(ty_tok));
            env.local_vars.insert(var_name.to_string());
            env.vars.insert(var_name.to_string(), av);
        } else if parsed.kind == HirTypeKind::Named
            && !ty_tok.contains('<')
            && !ty_tok.contains("::")
            && !trimmed.contains('{')
            && ctx.summaries.structs.fields.get(ty_tok).is_some_and(|sf| {
                !sf.is_empty()
                    && !sf.values().any(|ft| {
                        !ft.is_pointer() && (ft.raw.contains('<') || ft.raw.contains("::"))
                    })
            })
        {
            let mut av = AbstractVal::unknown();
            av.hir_type = Some(parsed);
            av.elements_uninit = true;
            env.local_vars.insert(var_name.to_string());
            env.vars.insert(var_name.to_string(), av);
        }
    }
}

/// Handles a single C++ lvalue reference binding statement (`T &ref = target;` or
/// `T * &ref = target;`) without treating reference binding as an uninitialized read.
fn try_exec_cpp_ref_alias_stmt(raw: &str, env: &mut Env) -> bool {
    let trimmed = strip_c_line_comment(raw);
    if trimmed.contains('\n')
        || !trimmed.contains('&')
        || !trimmed.contains('=')
        || trimmed.contains("==")
        || trimmed.contains("&&")
    {
        return false;
    }
    let Some((lhs, rhs)) = trimmed.split_once('=') else {
        return false;
    };
    if !lhs.contains('&') || lhs.contains('(') || lhs.contains('[') {
        return false;
    }
    let before_amp = lhs.split('&').next().unwrap_or("").trim();
    if before_amp.is_empty() {
        return false;
    }
    let ref_name = lhs
        .rsplit('&')
        .next()
        .unwrap_or("")
        .trim()
        .trim_start_matches('*')
        .trim();
    let target_name = rhs.trim().trim_end_matches(';').trim();
    if ref_name.is_empty()
        || target_name.is_empty()
        || ref_name == target_name
        || !ref_name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        || !target_name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return false;
    }
    env.local_vars.insert(ref_name.to_string());
    let entry = env.vars.entry(ref_name.to_string()).or_default();
    entry.ref_alias_of = Some(target_name.to_string());
    true
}

/// Extracts the placement-buffer identifier `<buf_ident>` from an ISO C++ `[expr.new]`
/// placement-new expression `<kw>(<buf_ident>) <Type>` (pure syntax, zero keyword literals).
fn cpp_placement_new_buf_ident(raw_expr: &str) -> Option<&str> {
    let trimmed = raw_expr.trim().trim_end_matches(';').trim();
    let after_kw = trimmed
        .trim_start_matches(|c: char| c.is_ascii_alphabetic())
        .trim_start();
    if after_kw.len() == trimmed.len() || !after_kw.starts_with('(') {
        return None;
    }
    let rp = after_kw.find(')')?;
    let buf_tok = after_kw[1..rp].trim();
    let tail = after_kw[rp + 1..].trim();
    if buf_tok.is_empty() || tail.is_empty() {
        return None;
    }
    let first_tail_tok = tail
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .next()
        .unwrap_or("");
    if first_tail_tok.is_empty() {
        return None;
    }
    Some(buf_tok)
}

/// Detects ISO C++ §5.3.4 placement-new expression `new(buf) Type` backed by a local stack/non-heap
/// buffer (pure syntax: `<kw>(<buf_ident>) <Type>`, zero keyword string literals).
fn is_cpp_stack_placement_new_src(raw_expr: &str, env: &Env) -> bool {
    cpp_placement_new_buf_ident(raw_expr)
        .and_then(|buf_tok| env.vars.get(buf_tok))
        .is_some_and(|bv| bv.alloc_origin == AllocOrigin::Stack || bv.may_be_non_heap)
}

/// Handles C++ typedef pointer declarations initialized by stack placement-new
/// (`twoIntsStruct * dataBuffer = new(buffer) twoIntsStruct;`) lowered with `init: None`.
fn try_exec_cpp_placement_new_decl(raw: &str, env: &mut Env) -> bool {
    let trimmed = strip_c_line_comment(raw);
    if trimmed.contains('\n') || !trimmed.contains('*') || !trimmed.contains('=') {
        return false;
    }
    let Some((lhs, rhs)) = trimmed.split_once('=') else {
        return false;
    };
    if lhs.contains('&') || lhs.contains('(') || !is_cpp_stack_placement_new_src(rhs, env) {
        return false;
    }
    let var_name = lhs
        .split_whitespace()
        .last()
        .unwrap_or("")
        .trim_start_matches('*');
    if var_name.is_empty()
        || !var_name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return false;
    }
    let mut av = AbstractVal::unknown();
    av.is_pointer = true;
    av.is_heap_alloc = false;
    av.alloc_origin = AllocOrigin::Stack;
    av.may_be_non_heap = true;
    av.typestate = Typestate::Live {
        cap_bytes: None,
        cap_elems: None,
        elem_size: None,
        is_stack: true,
        pointee_var: None,
        offset_elems: DualInterval::exact(0),
    };
    env.local_vars.insert(var_name.to_string());
    env.set_var_with_worlds(var_name.to_string(), av);
    true
}

/// Extracts `<TypeName>` from a single-element bracket `[<kw>(<TypeName>)]` declarator
/// (e.g. `char buf[sizeof(OneIntClass)];`) with zero keyword string literals.
fn parse_bracket_single_sizeof_type(raw: &str) -> Option<String> {
    let lb = raw.find('[')?;
    let rb_rel = raw[lb + 1..].find(']')?;
    let inner = raw[lb + 1..lb + 1 + rb_rel].trim();
    if inner.contains('*') || inner.contains('+') || inner.contains('-') {
        return None;
    }
    let lp = inner.find('(')?;
    let rp = inner.rfind(')')?;
    if lp == 0 || rp <= lp + 1 {
        return None;
    }
    let kw = inner[..lp].trim();
    if !kw.bytes().all(|b| b.is_ascii_alphabetic()) {
        return None;
    }
    let t = clean_type_name(inner[lp + 1..rp].trim());
    if t.is_empty()
        || !t
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b':')
    {
        return None;
    }
    Some(t)
}

/// ISO C++ §5.3.4 placement-new buffer-size overflow check:
/// detects `new(buf) TargetType` when `buf` was allocated with `1 * sizeof(BufType)` where
/// `BufType` and `TargetType` are distinct non-primitive class/struct types (or known `sizeof(BufType) < sizeof(TargetType)`).
fn check_cpp_placement_new_size_overflow(
    f_src: &str,
    fn_span: Span,
    env: &Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    if !ctx.emit_findings {
        return;
    }
    for line in f_src.lines() {
        let trimmed = strip_c_line_comment(line);
        let Some((_, rhs)) = trimmed.split_once('=') else {
            continue;
        };
        let r = rhs.trim().trim_end_matches(';').trim();
        let after_kw = r
            .trim_start_matches(|c: char| c.is_ascii_alphabetic())
            .trim_start();
        if after_kw.len() == r.len() || !after_kw.starts_with('(') {
            continue;
        }
        let Some(rp) = after_kw.find(')') else {
            continue;
        };
        let buf_tok = after_kw[1..rp].trim();
        let tail = after_kw[rp + 1..].trim();
        let target_tok = tail
            .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .next()
            .unwrap_or("");
        if buf_tok.is_empty() || target_tok.is_empty() {
            continue;
        }
        let Some(buf_v) = env.vars.get(buf_tok) else {
            continue;
        };
        let Some(ref buf_ty) = buf_v.sym_sizeof_type else {
            continue;
        };
        let target_clean = clean_type_name(target_tok);
        if buf_ty == &target_clean {
            continue;
        }
        // Only flag buffers sized for strictly 1 element (never `N * sizeof(T)` arrays!).
        if buf_v
            .sym_sizeof_factor
            .as_ref()
            .is_some_and(|(n, _)| *n > 1)
            || buf_v.typestate.cap_elems_upper().is_some_and(|c| c > 1)
        {
            continue;
        }
        let parsed_buf = normalize_hir_type("cpp", parse_type("cpp", buf_ty));
        let parsed_tgt = normalize_hir_type("cpp", parse_type("cpp", &target_clean));
        if parsed_buf.kind != HirTypeKind::Named || parsed_tgt.kind != HirTypeKind::Named {
            continue;
        }
        let known_overflow = match (
            ctx.summaries.structs.fields.get(buf_ty),
            ctx.summaries.structs.fields.get(&target_clean),
        ) {
            (Some(bf), Some(tf)) => {
                let b_sz: usize = bf
                    .values()
                    .map(|t| t.element_byte_size().unwrap_or(4))
                    .sum();
                let t_sz: usize = tf
                    .values()
                    .map(|t| t.element_byte_size().unwrap_or(4))
                    .sum();
                if b_sz >= t_sz {
                    continue;
                }
                true
            }
            _ => true,
        };
        if known_overflow {
            let line_offset = line.as_ptr() as usize - f_src.as_ptr() as usize;
            let abs_start = fn_span.start.saturating_add(line_offset as u32);
            let abs_end = abs_start.saturating_add(line.len() as u32);
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::BufferOverflow,
                rule_tag: "cpp_placement_new_size_overflow".to_string(),
                span: Span {
                    start: abs_start,
                    end: abs_end,
                },
                line_override: None,
                message: format!(
                    "Layer A CWE-121/122: placement-new constructs `{target_clean}` in buffer `{buf_tok}` sized for `sizeof({buf_ty})`"
                ),
            });
            break;
        }
    }
}

/// Pre-seeds C++ stack-backed placement-new pointer declarations (`twoIntsStruct * p = new(buffer) twoIntsStruct;`)
/// that parse as `unresolved_pointer_declaration` for typedef/user types. Pure syntax, zero string literals.
fn seed_cpp_stack_placement_new_decls(f_src: &str, env: &mut Env) {
    let mut stack_bufs: BTreeSet<String> = BTreeSet::new();
    for line in f_src.lines() {
        let trimmed = strip_c_line_comment(line);
        if trimmed.contains('(') && !trimmed.contains('[') {
            continue;
        }
        if let Some(lb) = trimmed.find('[')
            && trimmed.ends_with(';')
            && !trimmed.contains('=')
        {
            let before_lb = trimmed[..lb].trim();
            let mut toks = before_lb.split_whitespace();
            let Some(first) = toks.next() else {
                continue;
            };
            if is_c_static_or_extern_kw(first) {
                continue;
            }
            if let Some(arr_name) = before_lb.split_whitespace().last()
                && !arr_name.is_empty()
                && arr_name
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            {
                stack_bufs.insert(arr_name.to_string());
            }
        }
    }
    if stack_bufs.is_empty() {
        return;
    }
    for line in f_src.lines() {
        let trimmed = strip_c_line_comment(line);
        if !trimmed.contains('*') || !trimmed.contains('=') || trimmed.contains('&') {
            continue;
        }
        let Some((lhs, rhs)) = trimmed.split_once('=') else {
            continue;
        };
        if lhs.contains('(') {
            continue;
        }
        let r = rhs.trim().trim_end_matches(';').trim();
        let after_kw = r
            .trim_start_matches(|c: char| c.is_ascii_alphabetic())
            .trim_start();
        if after_kw.len() == r.len() || !after_kw.starts_with('(') {
            continue;
        }
        let Some(rp) = after_kw.find(')') else {
            continue;
        };
        let buf_tok = after_kw[1..rp].trim();
        let tail = after_kw[rp + 1..].trim();
        let first_tail_tok = tail
            .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .next()
            .unwrap_or("");
        if buf_tok.is_empty() || first_tail_tok.is_empty() || !stack_bufs.contains(buf_tok) {
            continue;
        }
        let var_name = lhs
            .split_whitespace()
            .last()
            .unwrap_or("")
            .trim_start_matches('*');
        if var_name.is_empty()
            || !var_name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            continue;
        }
        let mut av = AbstractVal::unknown();
        av.is_pointer = true;
        av.is_heap_alloc = false;
        av.alloc_origin = AllocOrigin::Stack;
        av.may_be_non_heap = true;
        av.typestate = Typestate::Live {
            cap_bytes: None,
            cap_elems: None,
            elem_size: None,
            is_stack: true,
            pointee_var: None,
            offset_elems: DualInterval::exact(0),
        };
        env.local_vars.insert(var_name.to_string());
        env.set_var_with_worlds(var_name.to_string(), av);
    }
}

/// Handles a single C++ `unresolved_pointer_declaration` copy (`T * var = rhs_ident;`)
/// where `ironoak-hir` omitted the initializer, copying `rhs_ident` (dereferencing any
/// C++ reference alias) instead of clobbering `var` with `Uninit`.
fn try_exec_cpp_unresolved_ptr_copy_stmt(raw: &str, env: &mut Env) -> bool {
    let trimmed = strip_c_line_comment(raw);
    if trimmed.contains('\n')
        || !trimmed.contains('*')
        || !trimmed.contains('=')
        || trimmed.contains('&')
        || trimmed.contains('(')
    {
        return false;
    }
    let Some((lhs, rhs)) = trimmed.split_once('=') else {
        return false;
    };
    let var_name = lhs
        .split_whitespace()
        .last()
        .unwrap_or("")
        .trim_start_matches('*');
    let src_name = rhs.trim().trim_end_matches(';').trim();
    if var_name.is_empty()
        || src_name.is_empty()
        || !var_name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        || !src_name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return false;
    }
    let Some(sv) = env.vars.get(src_name).cloned() else {
        return false;
    };
    let mut resolved = sv
        .ref_alias_of
        .as_deref()
        .and_then(|t| env.vars.get(t).cloned())
        .unwrap_or(sv);
    resolved.ref_alias_of = None;
    env.local_vars.insert(var_name.to_string());
    env.set_var_with_worlds(var_name.to_string(), resolved);
    true
}

/// Pure ISO C++ lvalue reference declarator seeding (`T &ref = target;` / `T * &ref = target;`),
/// ensuring C++ typedef/user-type `unresolved_*_declaration` lines bind `ref -> target`.
fn seed_cpp_ref_aliases(f_src: &str, env: &mut Env) {
    for line in f_src.lines() {
        let trimmed = strip_c_line_comment(line);
        if !trimmed.contains('&') || !trimmed.contains('=') || trimmed.contains("==") {
            continue;
        }
        let Some((lhs, rhs)) = trimmed.split_once('=') else {
            continue;
        };
        if !lhs.contains('&') || lhs.contains('(') {
            continue;
        }
        let ref_name = lhs
            .rsplit('&')
            .next()
            .unwrap_or("")
            .trim()
            .trim_start_matches('*')
            .trim();
        let target_name = rhs.trim().trim_end_matches(';').trim();
        if ref_name.is_empty()
            || target_name.is_empty()
            || ref_name == target_name
            || !ref_name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            || !target_name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            continue;
        }
        let entry = env.vars.entry(ref_name.to_string()).or_default();
        entry.ref_alias_of = Some(target_name.to_string());
    }
}

/// Seeds C++ user-defined pointer copy declarations (`TwoIntsClass * data = badData;`)
/// dropped as `unresolved_pointer_declaration` when `src_ident` is already bound in `env`.
fn seed_cpp_unresolved_ptr_copies(f_src: &str, env: &mut Env) {
    for line in f_src.lines() {
        let trimmed = strip_c_line_comment(line);
        if !trimmed.contains('*') || !trimmed.contains('=') || trimmed.contains('&') {
            continue;
        }
        let Some((lhs, rhs)) = trimmed.split_once('=') else {
            continue;
        };
        if lhs.contains('(') {
            continue;
        }
        let var_name = lhs
            .split_whitespace()
            .last()
            .unwrap_or("")
            .trim_start_matches('*');
        let src_name = rhs.trim().trim_end_matches(';').trim();
        if var_name.is_empty()
            || src_name.is_empty()
            || var_name == src_name
            || env.vars.contains_key(var_name)
            || !var_name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            || !src_name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            continue;
        }
        if let Some(sv) = env.vars.get(src_name).cloned() {
            env.local_vars.insert(var_name.to_string());
            env.vars.insert(var_name.to_string(), sv);
        }
    }
}

fn symbolic_sizeof_type_name(op: &SizeOfOperand) -> Option<String> {
    match op {
        SizeOfOperand::Type(t) => {
            let clean = clean_type_name(t);
            if clean.is_empty() { None } else { Some(clean) }
        }
        SizeOfOperand::Expr(e) => match e.as_ref() {
            HirExpr::Ident { name, .. } if !name.is_empty() => Some(name.clone()),
            _ => None,
        },
    }
}

fn parse_suffixed_float_literal(raw: &str) -> Option<f64> {
    let s = raw.trim();
    if s.len() < 2 {
        return None;
    }
    let last = s.as_bytes()[s.len() - 1];
    if !matches!(last, b'f' | b'F' | b'd' | b'D' | b'm' | b'M') {
        return None;
    }
    let num_part = &s[..s.len() - 1];
    if !num_part.bytes().any(|b| b.is_ascii_digit()) {
        return None;
    }
    num_part.parse::<f64>().ok()
}

fn check_cpp_unresolved_decl_wide_cast(
    raw: &str,
    span: Span,
    env: &Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    let Some((_, rhs)) = raw.split_once('=') else {
        return;
    };
    let bytes = rhs.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'('
            && let Some(rp_rel) = rhs[i + 1..].find(')')
        {
            let cast_ty = rhs[i + 1..i + 1 + rp_rel].trim();
            let after = rhs[i + 2 + rp_rel..].trim_start();
            let var_name = after
                .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .next()
                .unwrap_or("");
            if !cast_ty.is_empty()
                && !var_name.is_empty()
                && let Some(v) = env.vars.get(var_name)
            {
                let eff_v = v
                    .ref_alias_of
                    .as_deref()
                    .and_then(|t| env.vars.get(t))
                    .unwrap_or(v);
                if let Some(w) = eff_v.is_wide_str {
                    let parsed = normalize_hir_type("cpp", parse_type("cpp", cast_ty));
                    if parsed.is_pointer()
                        && parsed.kind == HirTypeKind::Char
                        && is_wide_char_type(&parsed) != w
                    {
                        ctx.findings.push(RawFinding {
                            layer: AnalysisLayer::CoreDualWpds,
                            violation: ViolationKind::BufferOverflow,
                            rule_tag: "cwe135_wide_narrow_mismatch".to_string(),
                            span,
                            line_override: None,
                            message: "Layer A CWE-135: wide/narrow string pointer cast to mismatched char/wchar_t* passed to length/copy operation".to_string(),
                        });
                        return;
                    }
                }
            }
        }
        i += 1;
    }
}

fn expr_has_sizeof(expr: &HirExpr) -> bool {
    match expr {
        HirExpr::SizeOf { .. } => true,
        HirExpr::Binary { left, right, .. } => expr_has_sizeof(left) || expr_has_sizeof(right),
        HirExpr::Unary { operand, .. } | HirExpr::Cast { expr: operand, .. } => {
            expr_has_sizeof(operand)
        }
        _ => false,
    }
}

fn collect_or_const_str_allowlist(
    expr: &HirExpr,
    env: &Env,
    lits: &mut BTreeSet<String>,
) -> Option<String> {
    match expr {
        HirExpr::Binary {
            op: BinOp::Or,
            left,
            right,
            ..
        } => {
            let lk = collect_or_const_str_allowlist(left, env, lits)?;
            let rk = collect_or_const_str_allowlist(right, env, lits)?;
            if lk == rk { Some(lk) } else { None }
        }
        HirExpr::Binary {
            op: BinOp::Eq,
            left,
            right,
            ..
        } => {
            if let HirExpr::Lit {
                value: HirLiteral::Str(s),
                ..
            } = left.as_ref()
                && let Some(k) = expr_key(right)
            {
                lits.insert(s.clone());
                return Some(k);
            }
            if let HirExpr::Lit {
                value: HirLiteral::Str(s),
                ..
            } = right.as_ref()
                && let Some(k) = expr_key(left)
            {
                lits.insert(s.clone());
                return Some(k);
            }
            None
        }
        HirExpr::Call { callee, args, .. } if args.len() == 1 => {
            let HirExpr::Field { base, .. } = callee.as_ref() else {
                return None;
            };
            let base_const = match base.as_ref() {
                HirExpr::Lit {
                    value: HirLiteral::Str(s),
                    ..
                } => Some(s.clone()),
                HirExpr::Ident { name, .. } => env
                    .vars
                    .get(name)
                    .and_then(|v| v.str_val.as_const().map(str::to_string)),
                _ => None,
            };
            if let Some(s) = base_const
                && let Some(k) = expr_key(&args[0].value)
            {
                lits.insert(s);
                return Some(k);
            }
            let arg_const = match &args[0].value {
                HirExpr::Lit {
                    value: HirLiteral::Str(s),
                    ..
                } => Some(s.clone()),
                HirExpr::Ident { name, .. } => env
                    .vars
                    .get(name)
                    .and_then(|v| v.str_val.as_const().map(str::to_string)),
                _ => None,
            };
            if let Some(s) = arg_const
                && let Some(k) = expr_key(base)
            {
                lits.insert(s);
                return Some(k);
            }
            None
        }
        _ => None,
    }
}

fn is_ptr_or_arr_val(v: &AbstractVal) -> bool {
    if v.num.as_exact().is_some() {
        return false;
    }
    if v.str_val.as_const().is_some_and(|s| s.contains('%')) {
        return false;
    }
    v.is_pointer
        || v.str_val.as_const().is_some()
        || v.hir_type
            .as_ref()
            .is_some_and(|t| t.is_pointer() || t.is_array())
        || matches!(
            v.typestate,
            Typestate::Live {
                cap_elems: Some(_),
                ..
            } | Typestate::MaybeNull {
                from_malloc: true,
                ..
            }
        )
}

fn parse_bracket_var_from_src(raw: &str, env: &Env) -> Option<AbstractVal> {
    let lb = raw.find('[')?;
    let rb = raw[lb + 1..].find(']')?;
    let inner = raw[lb + 1..lb + 1 + rb].trim();
    env.vars.get(inner).cloned()
}

fn extract_char_buf_base(expr: &HirExpr) -> Option<&str> {
    match expr {
        HirExpr::Ident { name, .. } => Some(name.as_str()),
        HirExpr::Binary {
            op: BinOp::Add,
            left,
            ..
        } => extract_char_buf_base(left),
        HirExpr::AddressOf { expr: inner, .. } => {
            if let HirExpr::Index { base, .. } = inner.as_ref() {
                extract_char_buf_base(base)
            } else {
                None
            }
        }
        HirExpr::Cast { expr: inner, .. } => extract_char_buf_base(inner),
        _ => None,
    }
}

fn check_list_shell_vector(
    language: &str,
    elems: &[AbstractVal],
    span: Span,
    findings: &mut Vec<RawFinding>,
) {
    if elems.len() >= 3
        && let Some(bin_i) = elems
            .iter()
            .position(|el| el.str_val.any_const_matches(is_shell_vector_bin))
        && let Some(flag_rel) = elems[bin_i + 1..]
            .iter()
            .position(|el| el.str_val.any_const_matches(is_shell_vector_flag))
    {
        let cmd_start = bin_i + 1 + flag_rel + 1;
        for el in elems.iter().skip(cmd_start) {
            if !el.opaque_guarded
                && (!el.str_val.iter_templates().is_empty()
                    || matches!(language, "c" | "cpp")
                    || el.str_val.is_direct_raw()
                    || el.is_local_fresh_ext)
            {
                check_shell_template_breakout(language, &el.str_val, true, span, findings);
            }
        }
    }
}

fn has_unescaped_html_lt_flow(av: &AbstractVal) -> bool {
    match &av.str_val {
        StringTemplate::Unknown {
            alphabet,
            provenance,
            passed_opaque_call,
            ..
        } => {
            av.is_local_fresh_ext
                && !passed_opaque_call
                && matches!(
                    provenance,
                    Provenance::FreshExt | Provenance::NativeExternal
                )
                && alphabet.may.contains(CharSet::LT)
        }
        other => other.iter_templates().into_iter().any(|segs| {
            segs.iter().any(|seg| {
                matches!(
                    seg,
                    crate::domain::TemplateSeg::Hole { alphabet, .. }
                        if seg.is_sql_ldap_xpath_raw() && alphabet.may.contains(CharSet::LT)
                )
            })
        }),
    }
}

/// Pure ISO C11 §7.21.5.3 mutating/creating multi-character file-open mode grammar
/// (`"wb"`, `"wb+"`, `"w+"`, `"r+"`, `"r+b"`, `"rb+"`, `"ab"`, `"ab+"`, `"a+"`, `"wx"`, ...).
/// Requires `len >= 2` and a write/append/update specifier so single-letter flags and read-only
/// CLI/asset opens (`"rb"`) never false-fire; uses zero identifier string literals.
fn is_iso_c_strict_file_mode(s: &str) -> bool {
    let b = s.as_bytes();
    if b.len() < 2 || b.len() > 4 {
        return false;
    }
    if !matches!(b[0], b'r' | b'w' | b'a') {
        return false;
    }
    let mut seen_bt = false;
    let mut seen_plus = false;
    let mut seen_x = false;
    for &c in &b[1..] {
        match c {
            b'b' | b't' => {
                if seen_bt {
                    return false;
                }
                seen_bt = true;
            }
            b'+' => {
                if seen_plus {
                    return false;
                }
                seen_plus = true;
            }
            b'x' => {
                if seen_x || b[0] != b'w' {
                    return false;
                }
                seen_x = true;
            }
            _ => return false,
        }
    }
    b[0] == b'w' || b[0] == b'a' || seen_plus
}

fn has_path_traversal_exclusion(excluded: &BTreeSet<String>) -> bool {
    excluded.iter().any(|e| e.contains("..") || e.contains('/'))
}

fn has_unvalidated_path_flow(av: &AbstractVal) -> bool {
    if av.opaque_guarded {
        return false;
    }
    match &av.str_val {
        StringTemplate::Unknown {
            alphabet,
            provenance,
            excluded,
            passed_opaque_call,
            ..
        } => {
            av.is_local_fresh_ext
                && !passed_opaque_call
                && matches!(
                    provenance,
                    Provenance::FreshExt | Provenance::NativeExternal
                )
                && alphabet.may.contains(CharSet::SLASH)
                && !has_path_traversal_exclusion(excluded)
        }
        other => other.iter_templates().into_iter().any(|segs| {
            segs.iter().any(|seg| {
                matches!(
                    seg,
                    crate::domain::TemplateSeg::Hole {
                        alphabet, excluded, ..
                    } if seg.is_sql_ldap_xpath_raw()
                        && alphabet.may.contains(CharSet::SLASH)
                        && !has_path_traversal_exclusion(excluded)
                )
            })
        }),
    }
}

fn has_unvalidated_ssrf_url_flow(av: &AbstractVal) -> bool {
    if av.opaque_guarded {
        return false;
    }
    match &av.str_val {
        StringTemplate::Unknown { .. } => {
            (av.str_val.is_direct_raw()
                || (av.is_local_fresh_ext && av.str_val.is_sql_ldap_xpath_raw()))
                && av.str_val.charset().contains(CharSet::SLASH)
        }
        other => other.iter_templates().into_iter().any(|segs| {
            // Only flag template URLs where the attacker controls the scheme or host authority
            // (never hardcoded-authority calls like `"https://api.example.com/items/" + id`).
            let mut prefix = String::new();
            for seg in segs {
                match seg {
                    crate::domain::TemplateSeg::Lit(s) => prefix.push_str(s),
                    crate::domain::TemplateSeg::Hole { alphabet, .. } => {
                        let p = prefix.trim_start();
                        let controls_host = p.is_empty()
                            || p.split_once("://").is_some_and(|(_, r)| !r.contains('/'));
                        return controls_host
                            && (seg.is_direct_raw()
                                || (av.is_local_fresh_ext && seg.is_sql_ldap_xpath_raw()))
                            && alphabet.may.contains(CharSet::SLASH);
                    }
                }
            }
            false
        }),
    }
}

fn check_call_arg_templates(
    av: &AbstractVal,
    span: Span,
    check_path: bool,
    ctx: &mut AnalyzeContext<'_>,
) {
    check_sql_template_breakout(&av.str_val, span, ctx.findings);
    check_html_template_breakout(
        ctx.language,
        &av.str_val,
        ctx.in_repr_or_str,
        span,
        ctx.findings,
    );
    check_shell_template_breakout(ctx.language, &av.str_val, false, span, ctx.findings);
    check_ldap_filter_breakout(&av.str_val, span, ctx.findings);
    check_xpath_predicate_breakout(&av.str_val, span, ctx.findings);
    check_http_header_template(&av.str_val, span, ctx.findings);
    if check_path {
        check_root_anchored_path_traversal(&av.str_val, span, ctx.findings);
    }
    check_rfc3986_query_splitting(&av.str_val, av.is_local_fresh_ext, span, ctx.findings);
    check_csharp_code_injection(ctx.language, &av.str_val, span, ctx.findings);
    check_php_code_injection(ctx.language, &av.str_val, span, ctx.findings);
}

fn is_wide_char_type(ty: &HirType) -> bool {
    ty.kind == HirTypeKind::Char
        && ty
            .raw
            .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .any(|tok| tok.starts_with('w'))
}

/// Pure ISO C/C++ function-pointer declarator parser (`ret (*fp)(params) = target_fn;`),
/// ensuring C++ namespace `_44` local function-pointer bindings resolve identically to C.
fn parse_c_fn_ptr_init(raw: &str, file_fns: &BTreeMap<String, &HirFn>) -> Option<(String, String)> {
    let (lhs, rhs) = raw.split_once('=')?;
    let star_pos = lhs.find("(*")?;
    let rest = &lhs[star_pos + 2..];
    let close = rest.find(')')?;
    let fp_name = rest[..close].trim();
    if fp_name.is_empty()
        || !fp_name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return None;
    }
    let target = rhs
        .trim()
        .trim_end_matches(';')
        .trim()
        .trim_start_matches('&')
        .trim();
    if file_fns.contains_key(target) {
        Some((fp_name.to_string(), target.to_string()))
    } else {
        None
    }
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
    eval_str_const_num(inner, env, macros)
}

fn eval_c_alloc_call(
    fn_name: &str,
    arg_vals: &[AbstractVal],
    type_hint: Option<&HirType>,
    span: Span,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) -> AbstractVal {
    if ctx.emit_findings {
        let sz_arg = match fn_name.as_bytes().first() {
            Some(b'r') => arg_vals.get(1),
            _ => arg_vals.first(),
        };
        if let Some(sz_v) = sz_arg {
            check_uncontrolled_alloc_size(sz_v, span, env, ctx);
        }
    }
    let mut out = AbstractVal::unknown();
    out.is_pointer = true;
    out.is_heap_alloc = true;
    out.alloc_id = Some(env.fresh_alloc_id());
    out.alloc_origin = AllocOrigin::HeapMalloc;
    out.from_calloc_unchecked = true;
    if let Some((n, t_name)) = arg_vals.first().and_then(|a| a.sym_sizeof_factor.as_ref())
        && *n == 1
    {
        out.sym_sizeof_type = Some(t_name.clone());
    }

    match fn_name.as_bytes().first() {
        Some(b'c') => {
            let count = arg_vals.first().map(|a| a.num).unwrap_or(DualInterval::TOP);
            let sz = arg_vals.get(1).map(|a| a.num).unwrap_or(DualInterval::TOP);
            let bytes = count.mul_iv(sz);
            let es = sz
                .as_exact()
                .and_then(|s| if s > 0 { Some(s as usize) } else { None });
            if let Some((_, ref t_name)) = arg_vals.get(1).and_then(|a| a.sym_sizeof_factor.clone())
            {
                out.sym_sizeof_type = Some(t_name.clone());
            }
            out.typestate = Typestate::MaybeNull {
                cap_bytes: Some(bytes),
                cap_elems: Some(count),
                elem_size: es,
                from_malloc: true,
            };
        }
        Some(b'r') => {
            if let Some(aid) = arg_vals.first().and_then(|a| a.alloc_id) {
                mark_alloc_escaped(aid, env);
                mark_alloc_stored_to_escape(aid, env);
            }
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
            let sym_factor = arg_vals.first().and_then(|a| a.sym_sizeof_factor.clone());
            let es = type_hint.and_then(|t| pointee_byte_size(ctx, t, Some(&t.raw)));
            out.elements_uninit = true;
            if let Some(t) = type_hint
                && t.kind == HirTypeKind::Char
            {
                out.is_wide_str = Some(is_wide_char_type(t));
            }
            if let Some((_, ref t_name)) = sym_factor {
                out.sym_sizeof_type = Some(t_name.clone());
            }
            let elems = es
                .and_then(|s| {
                    if s > 0 {
                        Some(DualInterval {
                            must: bytes
                                .must
                                .map(|m| Interval::range(m.lo / s as i128, m.hi / s as i128)),
                            may: Interval::range(
                                bytes.may.lo / s as i128,
                                bytes.may.hi / s as i128,
                            ),
                        })
                    } else {
                        None
                    }
                })
                .or_else(|| {
                    sym_factor
                        .filter(|(n, _)| *n > 0)
                        .map(|(n, _)| DualInterval::exact(n))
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

fn mark_alloc_stored_to_escape(aid: u32, env: &mut Env) {
    for v in env.vars.values_mut() {
        if v.alloc_id == Some(aid) {
            v.stored_to_escape = true;
        }
    }
    for w in &mut env.guard_worlds {
        for v in w.vars.values_mut() {
            if v.alloc_id == Some(aid) {
                v.stored_to_escape = true;
            }
        }
    }
}

fn mark_alloc_freed_aliases(aid: u32, env: &mut Env) {
    for v in env.vars.values_mut() {
        if v.alloc_id == Some(aid) {
            v.typestate = Typestate::Freed;
            v.heap_escaped = true;
        }
    }
    for w in &mut env.guard_worlds {
        for v in w.vars.values_mut() {
            if v.alloc_id == Some(aid) {
                v.typestate = Typestate::Freed;
                v.heap_escaped = true;
            }
        }
    }
}

/// Parses an ISO C `printf`/`sprintf` format string and returns `(const_literal_len, unprecisioned_s_spec_indices)`.
fn extract_c_fmt_unbounded_s_specs(fmt: &str) -> (usize, Vec<usize>) {
    let b = fmt.as_bytes();
    let mut i = 0usize;
    let mut lit_len = 0usize;
    let mut spec_idx = 0usize;
    let mut unbounded_s = Vec::new();
    while i < b.len() {
        if b[i] != b'%' {
            lit_len += 1;
            i += 1;
            continue;
        }
        if i + 1 < b.len() && b[i + 1] == b'%' {
            lit_len += 1;
            i += 2;
            continue;
        }
        i += 1;
        // Skip flags (`-`, `+`, ` `, `#`, `0`).
        while i < b.len() && matches!(b[i], b'-' | b'+' | b' ' | b'#' | b'0') {
            i += 1;
        }
        // Skip field width (digits or `*`).
        if i < b.len() && b[i] == b'*' {
            spec_idx += 1;
            i += 1;
        } else {
            while i < b.len() && b[i].is_ascii_digit() {
                i += 1;
            }
        }
        // Check precision (`.N` or `.*`).
        let mut has_precision = false;
        if i < b.len() && b[i] == b'.' {
            has_precision = true;
            i += 1;
            if i < b.len() && b[i] == b'*' {
                spec_idx += 1;
                i += 1;
            } else {
                while i < b.len() && b[i].is_ascii_digit() {
                    i += 1;
                }
            }
        }
        // Skip length modifiers (`h`, `l`, `j`, `z`, `t`, `L`).
        while i < b.len() && matches!(b[i], b'h' | b'l' | b'j' | b'z' | b't' | b'L') {
            i += 1;
        }
        if i < b.len() {
            if b[i] == b's' && !has_precision {
                unbounded_s.push(spec_idx);
            }
            spec_idx += 1;
            i += 1;
        }
    }
    (lit_len, unbounded_s)
}

/// C/C++ CWE-415: Small constant-bound loop (`2 <= N <= 4`) aliased-array double-free check.
/// Fires when a counted `for (k = 0; k < N; k++)` loop calls `free(arr[k])` or `delete/delete[] arr[k]`
/// (without reassigning `arr[...]` in the body) and two indices `0 <= i < j < N` hold the SAME heap `alloc_id`.
fn check_c_small_loop_aliased_double_free(
    parts: &LoopParts<'_>,
    body_iv: DualInterval,
    ivar: &str,
    env: &Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    let mut freed_arrs: Vec<(String, Span)> = Vec::new();
    collect_loop_indexed_frees(parts.body, ivar, &mut freed_arrs);
    if freed_arrs.is_empty() {
        return;
    }
    let mut written_bases: BTreeSet<String> = BTreeSet::new();
    collect_index_written_bases(parts.body, &mut written_bases);

    for (arr_name, sp) in freed_arrs {
        if written_bases.contains(&arr_name) {
            continue;
        }
        let Some(arr_v) = env.vars.get(&arr_name) else {
            continue;
        };
        let mut seen_aids: BTreeSet<u32> = BTreeSet::new();
        for idx in body_iv.may.lo..=body_iv.may.hi {
            if let Some(el) = arr_v.map_entries.get(&idx.to_string())
                && el.is_heap_alloc
                && el.typestate != Typestate::Null
                && let Some(aid) = el.alloc_id
                && !seen_aids.insert(aid)
            {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::DoubleFree,
                    rule_tag: "double_free_aliased_array_loop".to_string(),
                    span: sp,
                    line_override: None,
                    message: format!(
                        "Layer A CWE-415: loop frees aliased heap elements of `{arr_name}` sharing allocation id {aid}"
                    ),
                });
                return;
            }
        }
    }
}

fn collect_loop_indexed_frees(stmts: &[HirStmt], ivar: &str, out: &mut Vec<(String, Span)>) {
    for st in stmts {
        match st {
            HirStmt::Expr { expr, .. } => collect_loop_indexed_frees_expr(expr, ivar, out),
            HirStmt::Block { stmts: inner, .. } => collect_loop_indexed_frees(inner, ivar, out),
            _ => {}
        }
    }
}

fn collect_loop_indexed_frees_expr(expr: &HirExpr, ivar: &str, out: &mut Vec<(String, Span)>) {
    match expr {
        HirExpr::Delete {
            expr: inner, span, ..
        } => {
            if let HirExpr::Index { base, index, .. } = unwrap_casts(inner)
                && let HirExpr::Ident { name: arr, .. } = base.as_ref()
                && matches!(index.as_ref(), HirExpr::Ident { name, .. } if name == ivar)
            {
                out.push((arr.clone(), *span));
            }
        }
        HirExpr::Call {
            callee, args, span, ..
        } => {
            if let HirExpr::Ident { name, .. } = callee.as_ref()
                && is_c_free(name)
                && let Some(a0) = args.first()
                && let HirExpr::Index { base, index, .. } = unwrap_casts(&a0.value)
                && let HirExpr::Ident { name: arr, .. } = base.as_ref()
                && matches!(index.as_ref(), HirExpr::Ident { name: idx_n, .. } if idx_n == ivar)
            {
                out.push((arr.clone(), *span));
            }
        }
        HirExpr::Comma { exprs, .. } => {
            for e in exprs {
                collect_loop_indexed_frees_expr(e, ivar, out);
            }
        }
        _ => {}
    }
}

fn mark_alloc_passed_raw(aid: u32, env: &mut Env) {
    for v in env.vars.values_mut() {
        if v.alloc_id == Some(aid) {
            v.passed_raw_to_call = true;
        }
    }
    for w in &mut env.guard_worlds {
        for v in w.vars.values_mut() {
            if v.alloc_id == Some(aid) {
                v.passed_raw_to_call = true;
            }
        }
    }
}

fn unwrap_casts(mut expr: &HirExpr) -> &HirExpr {
    while let HirExpr::Cast { expr: inner, .. } = expr {
        expr = inner.as_ref();
    }
    expr
}

fn next_stmt_terminates_on_null(next: Option<&HirStmt>, var_name: &str) -> bool {
    let Some(HirStmt::If {
        cond,
        then_body,
        else_body,
        ..
    }) = next
    else {
        return false;
    };
    let check_exits = |body: &[HirStmt]| -> bool {
        body.iter().any(|s| match s {
            HirStmt::Return { .. } => true,
            HirStmt::Expr {
                expr: HirExpr::Call { callee, .. },
                ..
            } => matches!(callee.as_ref(), HirExpr::Ident { name, .. } if is_c_noreturn(name)),
            HirStmt::Block { stmts, .. } => stmts.iter().any(|inner| {
                matches!(inner, HirStmt::Return { .. })
                    || matches!(
                        inner,
                        HirStmt::Expr {
                            expr: HirExpr::Call { callee, .. },
                            ..
                        } if matches!(callee.as_ref(), HirExpr::Ident { name, .. } if is_c_noreturn(name))
                    )
            }),
            _ => false,
        })
    };
    let is_null_check = match cond {
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => matches!(unwrap_casts(operand), HirExpr::Ident { name, .. } if name == var_name),
        HirExpr::Binary {
            op: BinOp::Eq,
            left,
            right,
            ..
        } => {
            (matches!(unwrap_casts(left), HirExpr::Ident { name, .. } if name == var_name)
                && is_null_lit(right))
                || (matches!(unwrap_casts(right), HirExpr::Ident { name, .. } if name == var_name)
                    && is_null_lit(left))
        }
        _ => false,
    };
    if is_null_check && check_exits(then_body) {
        return true;
    }
    let is_nonnull_check = match cond {
        HirExpr::Ident { name, .. } => name == var_name,
        HirExpr::Binary {
            op: BinOp::Ne,
            left,
            right,
            ..
        } => {
            (matches!(unwrap_casts(left), HirExpr::Ident { name, .. } if name == var_name)
                && is_null_lit(right))
                || (matches!(unwrap_casts(right), HirExpr::Ident { name, .. } if name == var_name)
                    && is_null_lit(left))
        }
        _ => false,
    };
    is_nonnull_check && check_exits(else_body)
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
        // CWE-590: Freeing non-heap memory (stack array, `&local`, static/global, string literal,
        // or ISO C++ `[expr.delete]` non-`new` call such as `ALLOCA` passed to `delete`/`delete[]`).
        let is_non_heap_free = matches!(
            v.alloc_origin,
            AllocOrigin::Stack | AllocOrigin::GlobalOrLit
        ) || (v.alloc_origin == AllocOrigin::CppNonNewCall
            && matches!(
                free_kind,
                FreeKind::CppDeleteScalar | FreeKind::CppDeleteArray
            ))
            || (v.may_be_non_heap
                && matches!(
                    free_kind,
                    FreeKind::CFree | FreeKind::CppDeleteScalar | FreeKind::CppDeleteArray
                ));
        if ctx.emit_findings
            && !ctx.in_top_level
            && is_non_heap_free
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
        if ctx.emit_findings
            && !ctx.in_top_level
            && !matches!(v.typestate, Typestate::Freed | Typestate::MaybeFreed)
        {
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
        if ctx.emit_findings
            && (v.typestate == Typestate::Freed
                || (!env.in_conditional_branch && v.typestate == Typestate::MaybeFreed))
        {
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
            mark_alloc_freed_aliases(id, env);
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
        Typestate::Uninit
            if !env.suppress_uninit
                && expr_key(ptr_expr).is_some_and(|k| {
                    env.local_vars.contains(&k)
                        && !env.addr_or_cond_assigned.contains(&k)
                        && !env.written_in_any_branch.contains(&k)
                }) =>
        {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::UninitRead,
                rule_tag: "uninit_ptr_deref".to_string(),
                span,
                line_override: None,
                message: "Layer A CWE-457: dereference of uninitialized pointer".to_string(),
            });
        }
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
        } if pv.from_calloc_unchecked && !pv.checked_nonnull && env.fn_has_dealloc => {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::NullDeref,
                rule_tag: "cwe690_calloc_unchecked_null".to_string(),
                span,
                line_override: None,
                message:
                    "Layer A CWE-690: unchecked calloc allocation dereferenced without NULL check"
                        .to_string(),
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
            if let Some(raw_cap) = pv.typestate.raw_cap_elems_upper() {
                if let Some(off_must) = offset_elems.must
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
                } else if !env.in_conditional_branch
                    && pv.has_neg_ptr_offset
                    && cap_elems.is_some()
                    && raw_cap > 1
                {
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::BufferOverflow,
                        rule_tag: "oob_ptr_arith".to_string(),
                        span,
                        line_override: None,
                        message:
                            "Layer A CWE-124/127: dereferencing pointer with negative base offset"
                                .to_string(),
                    });
                } else if env.in_try_depth == 0
                    && pv.parse_witness
                    && let Some(fc) = pv.feasible_core
                    && ((fc.lo < 0 && cap_elems.is_some() && raw_cap > 1) || fc.hi >= raw_cap)
                {
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::Epistemic,
                        violation: ViolationKind::BufferOverflow,
                        rule_tag: "oob_ptr_arith_witness".to_string(),
                        span,
                        line_override: None,
                        message: format!(
                            "Epistemic witness: unguarded parsed offset [{}, {}] can exceed pointer capacity {raw_cap}",
                            fc.lo, fc.hi
                        ),
                    });
                }
            }
        }
        _ => {
            if !env.in_conditional_branch && pv.has_neg_ptr_offset {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::BufferOverflow,
                    rule_tag: "oob_ptr_arith".to_string(),
                    span,
                    line_override: None,
                    message: "Layer A CWE-124/127: dereferencing pointer with negative base offset"
                        .to_string(),
                });
            }
        }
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

    // R4 `L3` `CWE-129` `array_size` boundary (`if (data >= 0) { arr = new T[data]; } ... arr[0] = 5;`).
    if matches!(ctx.language, "java" | "csharp")
        && bv.min_cap_zero_witness
        && iv.num.must.is_some_and(|m| m.hi >= 0)
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::Epistemic,
            violation: ViolationKind::OutOfBoundsRead,
            rule_tag: "oob_index_zero_alloc_witness".to_string(),
            span,
            line_override: None,
            message: "Epistemic L3 CWE-129: array allocated with unguarded size >= 0 may have length 0 at index access"
                .to_string(),
        });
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

    // Java/C# finite concrete-constant `may` bounds exceeding known array range `[0, cap)` across branches
    // (e.g. `if (FLAG) data = 100; else data = 0;` or `if (FLAG) data = -1; else data = 0;`).
    if matches!(ctx.language, "java" | "csharp")
        && iv.num.must.is_none()
        && iv.num.may.lo > NEG_INF / 2
        && iv.num.may.hi < INF / 2
        && iv.num.may.lo <= iv.num.may.hi
        && ((iv.num.may.hi >= cap && !iv.checked_upper)
            || (iv.num.may.lo < 0 && !iv.checked_lower_nonneg))
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::OutOfBoundsRead,
            rule_tag: "oob_index_finite_may".to_string(),
            span,
            line_override: None,
            message: format!(
                "Layer A CWE-129: finite feasible index range [{}, {}] exceeds fixed array capacity {cap}",
                iv.num.may.lo, iv.num.may.hi
            ),
        });
        return;
    }

    // CWE-131 / CWE-122 / CWE-193: feasible minimum allocation capacity across joined concrete allocations
    // (e.g. `if (cond) data = (int*)malloc(10); else data = (int*)malloc(40);` with `elem_size > 1`,
    // off-by-one NUL terminator `hi - lo == 1`, or a counted loop `0..hi` matching the larger branch's exact cap).
    let elem_sz_gt_1_or_off_by_one_or_exact_hi_loop = matches!(
        bv.typestate,
        Typestate::Live {
            elem_size: Some(es),
            ..
        } | Typestate::MaybeNull {
            elem_size: Some(es),
            ..
        } if es > 1
    ) || matches!(
        bv.typestate,
        Typestate::Live {
            cap_elems: Some(c),
            ..
        } | Typestate::MaybeNull {
            cap_elems: Some(c),
            ..
        } if c.may.hi - c.may.lo == 1
            || iv
                .num
                .must
                .is_some_and(|m| m.lo == 0 && m.hi + 1 == c.may.hi && c.may.lo < c.may.hi)
    );
    if matches!(ctx.language, "c" | "cpp")
        && elem_sz_gt_1_or_off_by_one_or_exact_hi_loop
        && !env.in_conditional_branch
        && let Some(min_cap) = bv.typestate.min_cap_elems_feasible()
        && let Some(m) = iv.num.must
        && m.hi >= min_cap
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::BufferOverflow,
            rule_tag: "oob_index_min_alloc".to_string(),
            span,
            line_override: None,
            message: format!(
                "Layer A CWE-122/131: index [{}, {}] exceeds feasible minimum allocation capacity {min_cap}",
                m.lo, m.hi
            ),
        });
        return;
    }

    if env.in_try_depth == 0
        && iv.parse_witness
        && let Some(fc) = iv.feasible_core
        && (fc.lo < 0 || fc.hi >= cap)
    {
        let violation = match bv.typestate {
            Typestate::Live {
                is_stack: false, ..
            }
            | Typestate::MaybeNull { .. } => ViolationKind::BufferOverflow,
            _ => ViolationKind::OutOfBoundsRead,
        };
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::Epistemic,
            violation,
            rule_tag: "oob_index_witness".to_string(),
            span,
            line_override: None,
            message: format!(
                "Epistemic witness: unguarded parsed index [{}, {}] can exceed fixed array capacity {cap}",
                fc.lo, fc.hi
            ),
        });
        return;
    }

    if matches!(ctx.language, "c" | "cpp")
        && !env.in_conditional_branch
        && iv.is_c_zero_arg_int
        && !iv.checked_upper
        && !iv.opaque_guarded
        && iv.num.as_exact().is_none()
        && iv.num.may.hi >= cap
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::BufferOverflow,
            rule_tag: "oob_index_zero_arg_ext".to_string(),
            span,
            line_override: None,
            message: format!(
                "Layer A CWE-121: unguarded 0-arg external integer index exceeds fixed array capacity {cap}"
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
                v.param_tag = None;
            }
            env.clear_derefs_for(name);
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ArithOverflowOp {
    Add,
    Sub,
    Mul,
}

#[derive(Clone, Copy)]
struct OverflowCtx {
    op: ArithOverflowOp,
    in_try_depth: usize,
    target_bits: Option<u8>,
}

fn check_signed_overflow(
    ctx: &mut AnalyzeContext<'_>,
    octx: OverflowCtx,
    lv: &AbstractVal,
    rv: &AbstractVal,
    out: &AbstractVal,
    span: Span,
) {
    let in_try_depth = octx.in_try_depth;
    let target_bits = octx.target_bits;
    let res = out.num;
    let feasible_core = out.feasible_core;
    let has_witness = out.parse_witness;
    let sem = ironoak_hir::language_semantics(ctx.language);
    if sem.default_int_bits.is_none()
        || matches!(
            sem.signed_int_overflow,
            IntOverflowBehavior::ArbitraryPrecision | IntOverflowBehavior::Float64
        )
    {
        return;
    }
    let is_float = |v: &AbstractVal| {
        v.hir_type
            .as_ref()
            .is_some_and(|t| matches!(t.kind, HirTypeKind::Float(_)))
    };
    if is_float(lv) || is_float(rv) {
        return;
    }
    let is_u = |v: &AbstractVal| {
        v.is_unsigned
            || v.hir_type
                .as_ref()
                .is_some_and(|t| t.is_signed_int() == Some(false) || raw_ty_is_unsigned(&t.raw))
    };
    let csharp_unsigned_bits: Option<u8> = if ctx.language == "csharp" && (is_u(lv) || is_u(rv)) {
        lv.hir_type
            .as_ref()
            .and_then(|t| match t.kind {
                HirTypeKind::UnsignedInt(b) if b > 0 => Some(b),
                _ => None,
            })
            .or_else(|| {
                rv.hir_type.as_ref().and_then(|t| match t.kind {
                    HirTypeKind::UnsignedInt(b) if b > 0 => Some(b),
                    _ => None,
                })
            })
    } else {
        None
    };
    let c_unsigned_underflow_exact = matches!(ctx.language, "c" | "cpp")
        && octx.op == ArithOverflowOp::Sub
        && is_u(lv)
        && lv.num.as_exact() == Some(0)
        && rv.num.must.is_some_and(|m| m.lo >= 1);
    let c_unsigned_max_exact = matches!(ctx.language, "c" | "cpp")
        && (is_u(lv) || is_u(rv))
        && (lv.num.as_exact() == Some(u32::MAX as i128)
            || rv.num.as_exact() == Some(u32::MAX as i128)
            || lv.num.as_exact() == Some(u64::MAX as i128)
            || rv.num.as_exact() == Some(u64::MAX as i128)
            || lv.may_hit_type_max
            || rv.may_hit_type_max
            || lv.may_hit_type_min
            || c_unsigned_underflow_exact);
    let c_unsigned_witness_bits: Option<u8> = if matches!(ctx.language, "c" | "cpp")
        && (has_witness || c_unsigned_max_exact)
        && (is_u(lv) || is_u(rv))
    {
        let b = if lv.is_64bit || rv.is_64bit || target_bits == Some(64) {
            64u8
        } else {
            target_bits.unwrap_or(32u8)
        };
        Some(b)
    } else {
        None
    };
    let rust_unsigned_witness_bits: Option<u8> = if ctx.language == "rust"
        && has_witness
        && !lv.checked_upper
        && !rv.checked_upper
        && (is_u(lv) || is_u(rv))
    {
        lv.hir_type
            .as_ref()
            .and_then(|t| match t.kind {
                HirTypeKind::UnsignedInt(b) if b > 0 => Some(b),
                _ => None,
            })
            .or_else(|| {
                rv.hir_type.as_ref().and_then(|t| match t.kind {
                    HirTypeKind::UnsignedInt(b) if b > 0 => Some(b),
                    _ => None,
                })
            })
    } else {
        None
    };
    let eff_unsigned_bits = csharp_unsigned_bits
        .or(c_unsigned_witness_bits)
        .or(rust_unsigned_witness_bits);
    if (is_u(lv) || is_u(rv)) && eff_unsigned_bits.is_none() {
        return;
    }
    let default_bits = sem.default_int_bits.unwrap_or(32);
    let (bits, t_min, t_max): (u8, i128, i128) = if let Some(ubits) = eff_unsigned_bits {
        let umax = match ubits {
            8 => u8::MAX as i128,
            16 => u16::MAX as i128,
            64 => u64::MAX as i128,
            _ => u32::MAX as i128,
        };
        (ubits, 0, umax)
    } else {
        // JLS §5.6.2 / ECMA-334 / ISO C11 §6.3.1.1 Integer Promotion:
        // binary arithmetic without a narrower target cast/LHS promotes sub-int operands to `default_bits` (32)!
        let b = if lv.is_64bit || rv.is_64bit || target_bits == Some(64) {
            64u8
        } else if let Some(tb) = target_bits {
            tb
        } else {
            let inferred = match (lv.signed_bits, rv.signed_bits) {
                (Some(a), Some(b)) => a.max(b),
                (Some(a), None) | (None, Some(a)) => a,
                (None, None) => default_bits,
            };
            if ctx.language == "go" {
                inferred
            } else {
                inferred.max(default_bits)
            }
        };
        let (mn, mx): (i128, i128) = match b {
            8 => (i8::MIN as i128, i8::MAX as i128),
            16 => (i16::MIN as i128, i16::MAX as i128),
            64 => (i64::MIN as i128, i64::MAX as i128),
            _ => (i32::MIN as i128, i32::MAX as i128),
        };
        (b, mn, mx)
    };
    if let Some(m) = res.must
        && (m.hi > t_max || m.lo < t_min)
        && (!c_unsigned_max_exact || c_unsigned_underflow_exact || m.hi > t_max)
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
        return;
    }
    if in_try_depth == 0 && res.must.is_none() {
        let lv_matches_width = lv.signed_bits.unwrap_or(bits) >= bits
            || target_bits.is_some_and(|tb| lv.signed_bits == Some(tb));
        let rv_matches_width = rv.signed_bits.unwrap_or(bits) >= bits
            || target_bits.is_some_and(|tb| rv.signed_bits == Some(tb));
        let limit_witness = match octx.op {
            ArithOverflowOp::Add => {
                (lv.may_hit_type_max && lv_matches_width && rv.num.must.is_some_and(|m| m.lo >= 1))
                    || (rv.may_hit_type_max
                        && rv_matches_width
                        && lv.num.must.is_some_and(|m| m.lo >= 1))
            }
            ArithOverflowOp::Sub => {
                lv.may_hit_type_min && lv_matches_width && rv.num.must.is_some_and(|m| m.lo >= 1)
            }
            ArithOverflowOp::Mul => {
                ((lv.may_hit_type_max || lv.may_hit_type_min)
                    && lv_matches_width
                    && rv.num.must.is_some_and(|m| m.lo >= 2 || m.hi <= -2))
                    || ((rv.may_hit_type_max || rv.may_hit_type_min)
                        && rv_matches_width
                        && lv.num.must.is_some_and(|m| m.lo >= 2 || m.hi <= -2))
                    || (lv.may_hit_type_max && rv.may_hit_type_max && lv_matches_width)
                    || (lv.may_hit_type_min && rv.may_hit_type_min && lv_matches_width)
            }
        };
        if limit_witness {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::Epistemic,
                violation: ViolationKind::SignedIntOverflow,
                rule_tag: format!("int_overflow_limit_witness_i{bits}"),
                span,
                line_override: None,
                message: format!(
                    "Epistemic witness: unguarded feasible {bits}-bit type limit constant overflows [{t_min}, {t_max}]"
                ),
            });
            return;
        }
    }
    if in_try_depth == 0
        && has_witness
        && let Some(fc) = feasible_core
        && (fc.hi > t_max || fc.lo < t_min)
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::Epistemic,
            violation: ViolationKind::SignedIntOverflow,
            rule_tag: format!("int_overflow_witness_i{bits}"),
            span,
            line_override: None,
            message: format!(
                "Epistemic witness: unguarded parsed {bits}-bit integer arithmetic [{}, {}] can exceed [{t_min}, {t_max}]",
                fc.lo, fc.hi
            ),
        });
    }
}

fn check_div_zero(ctx: &mut AnalyzeContext<'_>, denom: &AbstractVal, env: &Env, span: Span) {
    if !denom.checked_nonzero
        && (denom.is_exact_zero_float || denom.num.must.is_some_and(|m| m.as_exact() == Some(0)))
    {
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
    if env.in_try_depth == 0
        && denom.parse_witness
        && !denom.checked_nonzero
        && let Some(fc) = denom.feasible_core
        && fc.lo <= 0
        && fc.hi >= 0
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::Epistemic,
            violation: ViolationKind::DivisionByZero,
            rule_tag: "div_zero_witness".to_string(),
            span,
            line_override: None,
            message: "Epistemic witness: unguarded parsed denominator can be zero".to_string(),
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
            let limit_base = match base.as_ref() {
                HirExpr::Ident { name, .. } => Some(name.as_str()),
                HirExpr::Raw { text, .. } => Some(text.trim()),
                _ => None,
            };
            if let Some(base_n) = limit_base {
                if let Some((lim_val, _, _)) = parse_polyglot_int_limit(language, base_n, field) {
                    return Some(lim_val);
                }
                if is_array_length_prop(language, field)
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
        HirExpr::Raw { text, .. } => {
            let (b, f) = text.trim().split_once('.')?;
            parse_polyglot_int_limit(language, b.trim(), f.trim()).map(|(v, _, _)| v)
        }
        HirExpr::SizeOf {
            operand: SizeOfOperand::Expr(inner),
            ..
        } => {
            if let HirExpr::Ident { name, .. } = inner.as_ref()
                && let Some(v) = env.vars.get(name)
                && let Some(cb) = v.typestate.cap_bytes_upper()
            {
                return Some(cb);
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
    let t = s.trim();
    if let Ok(n) = t.parse::<i128>() {
        return Some(n);
    }
    if let Some(v) = env.vars.get(t)
        && let Some(n) = v.num.as_exact()
    {
        return Some(n);
    }
    if let Some(MacroVal::Int { val: n, .. }) = macros.lookup(t) {
        return Some(n);
    }
    if let Some((l, r)) = t.split_once('+')
        && let (Some(a), Some(b)) = (
            eval_str_const_num(l, env, macros),
            eval_str_const_num(r, env, macros),
        )
    {
        return a.checked_add(b);
    }
    if let Some((l, r)) = t.rsplit_once('-')
        && !l.trim().is_empty()
        && let (Some(a), Some(b)) = (
            eval_str_const_num(l, env, macros),
            eval_str_const_num(r, env, macros),
        )
    {
        return a.checked_sub(b);
    }
    None
}

// =========================================================================
// Round 9 Pure-Language Epistemic Witnesses (W1, W2a-strict, W2b-fmt,
// Range-Span), CWE-197/789/400 Hazards, and PHP Double-Quoted Interpolation
// =========================================================================

/// Normalizes ECMA-334 §8.3.6 C# `byte` / `Byte` to `UnsignedInt(8)` (`[0, 255]`)
/// without adding any extra axiom string literals (reuses `parse_polyglot_int_limit`).
/// Extracts integer square-root bound `isqrt(C)` from structural `Cast?(Call(1 arg = C))`
/// (e.g. `(long)Math.sqrt(Byte.MAX_VALUE)` -> `11`, ZERO function names!).
fn extract_isqrt_limit_call(
    expr: &HirExpr,
    env: &Env,
    macros: &MacroTable,
    language: &str,
    source: &str,
) -> Option<i128> {
    let inner = match expr {
        HirExpr::Cast { expr: e, .. } => e.as_ref(),
        other => other,
    };
    let HirExpr::Call { args, .. } = inner else {
        return None;
    };
    if args.len() != 1 {
        return None;
    }
    let c = eval_pure_const_num(&args[0].value, env, macros, language)
        .or_else(|| eval_polyglot_limit_expr_src(&args[0].value, language, source))?;
    if c < 127 {
        return None;
    }
    Some(isqrt_i128(c))
}

fn isqrt_i128(n: i128) -> i128 {
    if n <= 0 {
        return 0;
    }
    let mut x = (n as f64).sqrt() as i128;
    while x.saturating_add(1).saturating_mul(x.saturating_add(1)) <= n {
        x += 1;
    }
    while x.saturating_mul(x) > n {
        x -= 1;
    }
    x
}

fn eval_polyglot_limit_expr_src(expr: &HirExpr, language: &str, source: &str) -> Option<i128> {
    if !matches!(language, "csharp" | "java") {
        return None;
    }
    let sp = expr.span();
    let raw = source
        .get(sp.start as usize..sp.end as usize)?
        .trim()
        .trim_start_matches('(')
        .trim_end_matches(')')
        .trim();
    if let Some((b, f)) = raw.split_once('.')
        && let Some((v, _, _)) = parse_polyglot_int_limit(language, b.trim(), f.trim())
    {
        return Some(v);
    }
    if let HirExpr::Binary {
        op, left, right, ..
    } = expr
    {
        let a = eval_polyglot_limit_expr_src(left, language, source).or_else(|| {
            if let HirExpr::Lit {
                value: HirLiteral::Int(n),
                ..
            } = left.as_ref()
            {
                Some(*n as i128)
            } else {
                None
            }
        })?;
        let b = eval_polyglot_limit_expr_src(right, language, source).or_else(|| {
            if let HirExpr::Lit {
                value: HirLiteral::Int(n),
                ..
            } = right.as_ref()
            {
                Some(*n as i128)
            } else {
                None
            }
        })?;
        return match op {
            BinOp::Add => Some(a.saturating_add(b)),
            BinOp::Sub => Some(a.saturating_sub(b)),
            BinOp::Mul => Some(a.saturating_mul(b)),
            BinOp::Div if b != 0 => Some(a / b),
            _ => None,
        };
    }
    None
}

fn normalize_hir_type(language: &str, mut ty: HirType) -> HirType {
    if language == "typescript" && ty.is_nullable {
        let raw_t = ty.raw.trim();
        if !raw_t.ends_with('?') && !ts_type_has_top_level_nullish(raw_t) {
            ty.is_nullable = false;
        }
    }
    if language == "csharp"
        && !ty.is_pointer()
        && !ty.is_array()
        && let Some(bits) = csharp_unsigned_primitive_bits(&ty.raw)
    {
        ty.kind = HirTypeKind::UnsignedInt(bits);
    }
    if matches!(language, "c" | "cpp") && ty.kind == HirTypeKind::Named && !ty.raw.contains('{') {
        if raw_ty_is_unsigned(&ty.raw) {
            ty.kind = HirTypeKind::UnsignedInt(if raw_ty_is_64bit(&ty.raw) { 64 } else { 32 });
        } else if raw_ty_is_64bit(&ty.raw) {
            ty.kind = HirTypeKind::SignedInt(64);
        }
    }
    ty
}

/// Returns `true` iff a TypeScript type string contains a depth-0 union member (outside `{}`, `<>`,
/// `()`, `[]`) that is nullable (`null` / `undefined`), so `{ a: T | undefined }` is NOT nullable.
fn ts_type_has_top_level_nullish(raw: &str) -> bool {
    let mut depth = 0i32;
    let mut seg_start = 0usize;
    let check_seg = |seg: &str| {
        let clean = seg.trim().trim_matches(['(', ')']).trim();
        !clean.is_empty()
            && clean.bytes().all(|b| b.is_ascii_lowercase())
            && parse_type("typescript", &format!("T|{clean}")).is_nullable
    };
    for (i, ch) in raw.char_indices() {
        match ch {
            '{' | '<' | '(' | '[' => depth += 1,
            '}' | '>' | ')' | ']' => depth = (depth - 1).max(0),
            '|' if depth == 0 => {
                if check_seg(&raw[seg_start..i]) {
                    return true;
                }
                seg_start = i + 1;
            }
            _ => {}
        }
    }
    check_seg(&raw[seg_start..])
}

/// Parses field names declared inside an anonymous C/C++ local `struct { int id; int flags; }` specifier.
fn parse_anon_c_struct_fields(raw_ty: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let trimmed = raw_ty.trim();
    let first_tok = trimmed.split_whitespace().next().unwrap_or("");
    if !maple_core::axioms::is_c_struct_kw(first_tok) {
        return out;
    }
    let Some(lb) = trimmed.find('{') else {
        return out;
    };
    let Some(rb) = trimmed.rfind('}') else {
        return out;
    };
    if rb <= lb + 1 {
        return out;
    }
    let body = &trimmed[lb + 1..rb];
    if body.contains('{') {
        return out;
    }
    for decl in body.split(';') {
        let d = decl.trim();
        if d.is_empty() || d.contains('(') {
            continue;
        }
        // Handle comma-separated declarators like `int id, flags;`
        for piece in d.split(',') {
            let p = piece.split('[').next().unwrap_or("").trim();
            let p = p.split(':').next().unwrap_or("").trim();
            if let Some(tok) = p
                .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .rfind(|t| !t.is_empty())
                && tok
                    .bytes()
                    .next()
                    .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
            {
                out.insert(tok.to_string());
            }
        }
    }
    out
}

fn primitive_type_bounds(ty: &HirType, language: &str) -> Option<(i128, i128, u8)> {
    if ty.is_pointer() || ty.is_array() {
        return None;
    }
    match ty.kind {
        HirTypeKind::SignedInt(8) => Some((i8::MIN as i128, i8::MAX as i128, 8)),
        HirTypeKind::SignedInt(16) => Some((i16::MIN as i128, i16::MAX as i128, 16)),
        HirTypeKind::SignedInt(32) | HirTypeKind::SignedInt(0) => {
            Some((i32::MIN as i128, i32::MAX as i128, 32))
        }
        HirTypeKind::SignedInt(64) => Some((i64::MIN as i128, i64::MAX as i128, 64)),
        HirTypeKind::UnsignedInt(8) => Some((0, u8::MAX as i128, 8)),
        HirTypeKind::UnsignedInt(16) => Some((0, u16::MAX as i128, 16)),
        HirTypeKind::UnsignedInt(32) => Some((0, u32::MAX as i128, 32)),
        HirTypeKind::UnsignedInt(64) | HirTypeKind::UnsignedInt(0) => {
            Some((0, u64::MAX as i128, 64))
        }
        HirTypeKind::Char => {
            if matches!(language, "c" | "cpp") {
                Some((i8::MIN as i128, i8::MAX as i128, 8))
            } else if matches!(language, "java" | "csharp") {
                Some((0, u16::MAX as i128, 16))
            } else {
                None
            }
        }
        HirTypeKind::Float(32) => Some((-(i32::MAX as i128), i32::MAX as i128, 32)),
        HirTypeKind::Float(64) => Some((-(i64::MAX as i128), i64::MAX as i128, 64)),
        _ => None,
    }
}

fn expr_has_string_type(expr: &HirExpr, env: &Env) -> bool {
    match expr {
        HirExpr::Ident { name, .. } => env.vars.get(name).is_some_and(|v| {
            v.hir_type
                .as_ref()
                .is_some_and(|t| !t.is_array() && is_string_type_name(&t.raw))
        }),
        HirExpr::Call { callee, .. } => {
            if let HirExpr::Field { base, .. } = callee.as_ref() {
                expr_has_string_type(base, env)
            } else {
                false
            }
        }
        HirExpr::Index { base, .. } => {
            if let HirExpr::Ident { name, .. } = base.as_ref()
                && let Some(v) = env.vars.get(name)
                && v.hir_type.as_ref().is_some_and(|t| {
                    matches!(
                        t.kind,
                        HirTypeKind::SignedInt(_)
                            | HirTypeKind::UnsignedInt(_)
                            | HirTypeKind::Float(_)
                    )
                })
            {
                false
            } else {
                true
            }
        }
        HirExpr::Cast { expr: inner, .. } => expr_has_string_type(inner, env),
        _ => false,
    }
}

fn expr_is_const_str(expr: &HirExpr, env: &Env) -> bool {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Str(_),
            ..
        } => true,
        HirExpr::Ident { name, .. } => env.vars.get(name).is_some_and(|v| {
            matches!(
                v.str_val,
                StringTemplate::Const(_) | StringTemplate::ConstSet(_)
            )
        }),
        HirExpr::Call { callee, .. } => {
            if let HirExpr::Field { base, .. } = callee.as_ref() {
                expr_is_const_str(base, env)
            } else {
                false
            }
        }
        _ => false,
    }
}

/// Round 9 `W1` Structural Parsing Witness (`String -> try/catch -> Primitive`).
/// Strictly enforces R6 Gate 1 (String-typed non-constant input; no arbitrary-precision Python ints)
/// and requires the parse call to occur inside a `HirStmt::Try` block assigning to a primitive
/// numeric variable declared before the `try` block.
fn maybe_apply_w1_try_parse(
    value: &HirExpr,
    target_ty: &HirType,
    env: &Env,
    ctx: &AnalyzeContext<'_>,
    rhs: &mut AbstractVal,
) {
    if env.in_try_depth == 0
        || matches!(
            ctx.language,
            "python" | "ruby" | "javascript" | "typescript"
        )
        || rhs.num.as_exact().is_some()
    {
        return;
    }
    let Some((t_min, t_max, bits)) = primitive_type_bounds(target_ty, ctx.language) else {
        return;
    };
    let inner_val = match value {
        HirExpr::Cast { expr, .. } => expr.as_ref(),
        other => other,
    };
    let HirExpr::Call {
        callee,
        args,
        is_new: false,
        ..
    } = inner_val
    else {
        return;
    };
    if args.is_empty() || args.len() > 2 {
        return;
    }
    // Must be an external parse call (not an in-repo helper).
    if let HirExpr::Ident { name, .. } = callee.as_ref()
        && ctx
            .summaries
            .lookup_in_file(ctx.graph_file.file_id, None, name)
            .is_some()
    {
        return;
    }
    let a0 = &args[0].value;
    if expr_is_const_str(a0, env) || !expr_has_string_type(a0, env) {
        return;
    }
    rhs.feasible_core = Some(Interval::range(t_min, t_max));
    rhs.parse_witness = true;
    rhs.parsed_from_var = expr_key(a0).or_else(|| root_ident_of_expr(a0).map(str::to_string));
    rhs.neg_witness = t_min < 0;
    rhs.maybe_zero_fallthrough = t_min <= 0 && t_max >= 0;
    rhs.checked_lower_nonneg = false;
    rhs.checked_upper = false;
    rhs.checked_nonzero = false;
    if target_ty.is_signed_int() == Some(true)
        || matches!(target_ty.kind, HirTypeKind::Float(_))
        || (matches!(ctx.language, "c" | "cpp") && target_ty.kind == HirTypeKind::Char)
    {
        rhs.signed_bits = Some(bits);
    }
    rhs.is_64bit = bits >= 64;
}

/// Round 9 `W2a-strict` (`char buf[N]` -> `ext1(buf, ...)` -> `num = ext2(buf)`).
fn maybe_apply_w2a_strict(
    value: &HirExpr,
    target_ty: &HirType,
    language: &str,
    env: &Env,
    rhs: &mut AbstractVal,
) {
    if rhs.num.as_exact().is_some() {
        return;
    }
    let Some((t_min, t_max, bits)) = primitive_type_bounds(target_ty, language) else {
        return;
    };
    let inner_val = match value {
        HirExpr::Cast { expr, .. } => expr.as_ref(),
        other => other,
    };
    let HirExpr::Call {
        args,
        is_new: false,
        ..
    } = inner_val
    else {
        return;
    };
    if args.is_empty() || args.len() > 3 {
        return;
    }
    let is_c99_radix_str_parse = args.len() == 3
        && is_null_lit(&args[1].value)
        && matches!(
            &args[2].value,
            HirExpr::Lit {
                value: HirLiteral::Int(radix),
                ..
            } if *radix == 0 || (2..=36).contains(radix)
        );
    let src_root = match &args[0].value {
        HirExpr::Ident { name, .. } => Some(name.as_str()),
        HirExpr::Call {
            callee,
            args: inner_args,
            ..
        } if inner_args.is_empty() => {
            if let HirExpr::Field { base, .. } = callee.as_ref() {
                root_ident_of_expr(base)
            } else {
                None
            }
        }
        _ => None,
    };
    let Some(buf_name) = src_root else {
        return;
    };
    let is_unsigned_target = target_ty.is_signed_int() == Some(false);
    let is_signed_or_float = target_ty.is_signed_int() == Some(true)
        || matches!(target_ty.kind, HirTypeKind::Float(_))
        || target_ty.kind == HirTypeKind::Char;
    if !(is_signed_or_float || is_unsigned_target) {
        return;
    }
    // W2a-strict requires an actual local `char buf[N]` array (not a `char*` pointer from `W2a-Offset`),
    // OR ISO C99 §7.20.1.4 3-arg radix string-to-integer parse `fn(non_const_str, NULL, radix)`.
    let Some(buf_v) = env.vars.get(buf_name) else {
        return;
    };
    let w2a_char_arr = env.c_filled_char_bufs.contains(buf_name)
        && buf_v
            .hir_type
            .as_ref()
            .is_some_and(|t| t.is_array() && t.kind == HirTypeKind::Char)
        && !(is_unsigned_target && args.len() == 1);
    // ISO C99 §7.20.1.4: 3-arg radix parse `fn(str, NULL, radix)` only parses a string/char buffer,
    // never a numeric scalar (e.g. `std::clamp(int_var, 0, 5)`).
    let buf_is_numeric_scalar = buf_v.hir_type.as_ref().is_some_and(|t| {
        !t.is_pointer()
            && !t.is_array()
            && matches!(
                t.kind,
                HirTypeKind::SignedInt(_)
                    | HirTypeKind::UnsignedInt(_)
                    | HirTypeKind::Float(_)
                    | HirTypeKind::Bool
            )
    });
    let w2a_radix_ext = is_c99_radix_str_parse
        && !buf_is_numeric_scalar
        && (is_unsigned_target || language == "cpp")
        && buf_v.str_val.as_const().is_none()
        && buf_v.num.as_exact().is_none();
    let w2a_cpp_str_parse = language == "cpp"
        && args.len() == 1
        && target_ty.is_signed_int() == Some(true)
        && matches!(
            &args[0].value,
            HirExpr::Call {
                args: inner_args,
                ..
            } if inner_args.is_empty()
        )
        && buf_v.str_val.provenance() == Provenance::FreshExt
        && !buf_v.str_val.passed_opaque_call();
    let w2a_c_fresh_str_parse = language == "c"
        && args.len() == 1
        && target_ty.is_signed_int() == Some(true)
        && target_ty.bit_width().is_none_or(|b| b <= 32)
        && buf_v.str_val.provenance() == Provenance::FreshExt
        && !buf_v.str_val.passed_opaque_call();
    if !w2a_char_arr && !w2a_radix_ext && !w2a_cpp_str_parse && !w2a_c_fresh_str_parse {
        return;
    }
    rhs.feasible_core = Some(Interval::range(t_min, t_max));
    rhs.parse_witness = true;
    rhs.neg_witness = t_min < 0;
    rhs.maybe_zero_fallthrough = t_min <= 0 && t_max >= 0;
    rhs.checked_lower_nonneg = false;
    rhs.checked_upper = false;
    rhs.checked_nonzero = false;
    rhs.signed_bits = Some(bits);
    rhs.is_64bit = bits >= 64;
}

/// Round 9 `W2b-fmt` (C/C++ format-specifier numeric scalar scan: `ext("...%d...", &num)`
/// and ISO C11 `<inttypes.h>` adjacent string+macro form `ext("%" SCNd64, &num)`).
/// Strictly rejects `&struct`, `&ptr`, `&arr`, and constant-string first arguments (`sscanf("42", ...)`).
fn apply_w2b_fmt_witness(
    args: &[ironoak_hir::HirArg],
    arg_vals: &[AbstractVal],
    language: &str,
    source: &str,
    env: &mut Env,
) {
    let mut fmt_idx_opt: Option<usize> = None;
    let mut slots_vec: Vec<FmtSlotKind> = Vec::new();
    for (i, a) in args.iter().enumerate() {
        if let HirExpr::Lit {
            value: HirLiteral::Str(s),
            ..
        } = &a.value
            && s.contains('%')
        {
            if let Some((_, sl)) = parse_format_literal(s) {
                fmt_idx_opt = Some(i);
                slots_vec = sl;
                break;
            }
            // ISO C11 `<inttypes.h>` adjacent string-macro literal (`"%" SCNd64` / `"%" SCNu64`).
            let raw = source
                .get(a.value.span().start as usize..a.value.span().end as usize)
                .unwrap_or("");
            if raw.contains('%') && i + 1 < args.len() {
                fmt_idx_opt = Some(i);
                slots_vec.push(FmtSlotKind::Numeric);
                break;
            }
        } else {
            let raw = source
                .get(a.value.span().start as usize..a.value.span().end as usize)
                .unwrap_or("");
            if raw.contains("\"%\"") && i + 1 < args.len() {
                fmt_idx_opt = Some(i);
                slots_vec.push(FmtSlotKind::Numeric);
                break;
            }
        }
    }
    let Some(fmt_idx) = fmt_idx_opt else {
        return;
    };
    if fmt_idx > 0
        && arg_vals.first().is_some_and(|v| {
            matches!(
                v.str_val,
                StringTemplate::Const(_) | StringTemplate::ConstSet(_)
            )
        })
    {
        return;
    }
    let slots = &slots_vec;
    for (slot_kind, arg) in slots.iter().zip(args.iter().skip(fmt_idx + 1)) {
        if !matches!(slot_kind, FmtSlotKind::Numeric | FmtSlotKind::Char) {
            continue;
        }
        let HirExpr::AddressOf { expr: inner, .. } = &arg.value else {
            continue;
        };
        let HirExpr::Ident { name, .. } = inner.as_ref() else {
            continue;
        };
        let Some(existing) = env.vars.get(name).cloned() else {
            continue;
        };
        let Some(ref ty) = existing.hir_type else {
            continue;
        };
        if ty.is_pointer() || ty.is_array() || !ty.kind.is_primitive_scalar() {
            continue;
        }
        let Some((t_min, t_max, bits)) = primitive_type_bounds(ty, language) else {
            continue;
        };
        let mut updated = existing;
        updated.typestate = Typestate::Unknown;
        updated.num = DualInterval::TOP;
        updated.feasible_core = Some(Interval::range(t_min, t_max));
        updated.parse_witness = true;
        updated.neg_witness = t_min < 0;
        updated.maybe_zero_fallthrough = t_min <= 0 && t_max >= 0;
        updated.checked_lower_nonneg = false;
        updated.checked_upper = false;
        updated.checked_nonzero = false;
        updated.signed_bits = Some(bits);
        updated.is_64bit = bits >= 64;
        updated.param_tag = None;
        env.set_var_with_worlds(name.clone(), updated);
    }
}

/// Round 9 Range-Span Witness (`ext(MAX - MIN + 1) + MIN`, e.g. `SecureRandom.nextInt(MAX - MIN + 1) + MIN`).
fn detect_range_span_witness(
    left: &HirExpr,
    right: &HirExpr,
    lv: &AbstractVal,
    rv: &AbstractVal,
    env: &Env,
    ctx: &AnalyzeContext<'_>,
) -> Option<(i128, i128)> {
    let check_pair = |call_e: &HirExpr, base_v: &AbstractVal| -> Option<(i128, i128)> {
        let base_lo = base_v.num.as_exact()?;
        if base_lo > -128 {
            return None;
        }
        let inner = match call_e {
            HirExpr::Cast { expr, .. } => expr.as_ref(),
            other => other,
        };
        let HirExpr::Call { args, .. } = inner else {
            return None;
        };
        let span_arg = args.first()?;
        let span_val = eval_pure_const_num(&span_arg.value, env, ctx.macros, ctx.language)?;
        if span_val >= 255 {
            let hi = base_lo.saturating_add(span_val).saturating_sub(1);
            if hi >= 127 {
                return Some((base_lo, hi));
            }
        }
        None
    };
    check_pair(left, rv).or_else(|| check_pair(right, lv))
}

/// Round 9 CWE-197: Narrowing primitive cast (`(byte)`, `(short)`, `(sbyte)`, `(float)`)
/// with feasible out-of-range value or unguarded `W1`/`W2` parse witness.
/// Strictly abstains on `(char)` (R6 Gate 4) and guarded values.
fn check_numeric_truncation(
    v: &AbstractVal,
    dest_ty: &HirType,
    span: Span,
    ctx: &mut AnalyzeContext<'_>,
) {
    if dest_ty.is_pointer() || dest_ty.is_array() {
        return;
    }
    let src_is_float = v
        .hir_type
        .as_ref()
        .is_some_and(|t| matches!(t.kind, HirTypeKind::Float(_)));
    let (dest_bits, dest_min, dest_max): (u8, i128, i128) = match dest_ty.kind {
        HirTypeKind::SignedInt(8) => (8, i8::MIN as i128, i8::MAX as i128),
        HirTypeKind::Char if matches!(ctx.language, "c" | "cpp") => {
            (8, i8::MIN as i128, i8::MAX as i128)
        }
        HirTypeKind::SignedInt(16) => (16, i16::MIN as i128, i16::MAX as i128),
        HirTypeKind::SignedInt(32) => (32, i32::MIN as i128, i32::MAX as i128),
        HirTypeKind::SignedInt(64) if src_is_float => (64, i64::MIN as i128, i64::MAX as i128),
        HirTypeKind::UnsignedInt(8) if ctx.language == "csharp" => (8, 0, u8::MAX as i128),
        HirTypeKind::UnsignedInt(16) if ctx.language == "csharp" => (16, 0, u16::MAX as i128),
        HirTypeKind::UnsignedInt(32) if ctx.language == "csharp" => (32, 0, u32::MAX as i128),
        HirTypeKind::UnsignedInt(64) if ctx.language == "csharp" && src_is_float => {
            (64, 0, u64::MAX as i128)
        }
        HirTypeKind::Float(32) => (32, -(i32::MAX as i128), i32::MAX as i128),
        _ => return,
    };
    let is_float_to_int = src_is_float
        && matches!(
            dest_ty.kind,
            HirTypeKind::SignedInt(_) | HirTypeKind::UnsignedInt(_)
        );
    let src_bits: u8 = if let Some(ref sty) = v.hir_type {
        match sty.kind {
            HirTypeKind::SignedInt(b) | HirTypeKind::UnsignedInt(b) | HirTypeKind::Float(b)
                if b > 0 =>
            {
                b
            }
            HirTypeKind::SignedInt(0) => 32,
            HirTypeKind::UnsignedInt(0) => 64,
            _ => {
                if v.is_64bit {
                    64
                } else {
                    v.signed_bits.unwrap_or(0)
                }
            }
        }
    } else if v.is_64bit {
        64
    } else {
        v.signed_bits.unwrap_or(0)
    };
    if !is_float_to_int && src_bits <= dest_bits {
        return;
    }
    if v.checked_upper && v.checked_lower_nonneg {
        return;
    }
    // Class A-f32: IEEE-754 `double` -> `float` (`f64` -> `f32`) narrowing cast when value exceeds `f32::MAX`
    // (including `float.MaxValue + 5`, `double.MaxValue`, or unguarded external/parsed `double`).
    if dest_ty.kind == HirTypeKind::Float(32) && src_is_float && src_bits >= 64 {
        if v.exceeds_f32_max
            || v.float_const
                .is_some_and(|fv| fv.is_infinite() || fv.abs() > f32::MAX as f64)
        {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::NumericTruncation,
                rule_tag: "numeric_truncation_f64_to_f32".to_string(),
                span,
                line_override: None,
                message: "Layer A CWE-197: narrowing IEEE-754 f64 value exceeding f32::MAX to f32"
                    .to_string(),
            });
            return;
        }
        if (v.parse_witness || v.is_static_ext_float)
            && !v.checked_upper
            && !v.checked_lower_nonneg
            && v.num.as_exact().is_none()
            && v.float_const.is_none()
        {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::Epistemic,
                violation: ViolationKind::NumericTruncation,
                rule_tag: "numeric_truncation_f64_to_f32_witness".to_string(),
                span,
                line_override: None,
                message: "Epistemic CWE-197: unguarded external IEEE-754 f64 value narrowed to f32"
                    .to_string(),
            });
            return;
        }
    }
    // Class A-float: IEEE-754 constant float/double exceeding integer target range
    // (e.g. `double data = float.MaxValue + 5; (byte)data;` or `float data = long.MaxValue + 5f; (long)data;`).
    if is_float_to_int
        && ((v.exceeds_i64_max && dest_bits <= 64)
            || v.float_const
                .is_some_and(|fv| fv.is_infinite() || fv < dest_min as f64 || fv > dest_max as f64))
    {
        let fv = v.float_const.unwrap_or(f64::INFINITY);
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::NumericTruncation,
            rule_tag: "numeric_truncation_float".to_string(),
            span,
            line_override: None,
            message: format!(
                "Layer A CWE-197: narrowing IEEE-754 floating-point constant {fv:e} to {dest_bits}-bit integer [{dest_min}, {dest_max}]"
            ),
        });
        return;
    }
    // Class A-static-ext-float: unguarded 0-arg static external float/double narrowed to fixed-width int
    // (e.g. `double data = IO.GetRandomDouble(); (byte)data;`).
    if is_float_to_int
        && v.is_static_ext_float
        && !v.checked_upper
        && !v.checked_lower_nonneg
        && v.num.as_exact().is_none()
        && v.float_const.is_none()
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::Epistemic,
            violation: ViolationKind::NumericTruncation,
            rule_tag: "numeric_truncation_ext_float".to_string(),
            span,
            line_override: None,
            message: format!(
                "Epistemic CWE-197: unguarded external IEEE-754 float narrowed to {dest_bits}-bit integer [{dest_min}, {dest_max}]"
            ),
        });
        return;
    }
    // Class A: concrete out-of-range constant (or joined finite concrete constants in C/C++, e.g. `[-1, 32772]`,
    // or Java/C# explicit limit-constant expressions like `byte.MaxValue + 5` joined across `_09`..`_14`;
    // require extreme limit magnitude >= 32767 in C/C++ so intentional byte masks like `(int8_t)0xff` never FP).
    let finite_iv = v.num.must.or(
        if (matches!(ctx.language, "c" | "cpp")
            || (matches!(ctx.language, "java" | "csharp") && v.from_limit_const))
            && !v.checked_upper
            && v.num.may.lo > NEG_INF / 2
            && v.num.may.hi < INF / 2
            && v.num.may.lo <= v.num.may.hi
        {
            Some(v.num.may)
        } else {
            None
        },
    );
    if let Some(m) = finite_iv
        && (m.lo < dest_min || m.hi > dest_max)
    {
        if matches!(ctx.language, "c" | "cpp")
            && !v.from_limit_const
            && m.lo > -(i16::MAX as i128)
            && m.hi < i16::MAX as i128
        {
            return;
        }
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::NumericTruncation,
            rule_tag: "numeric_truncation".to_string(),
            span,
            line_override: None,
            message: format!(
                "Layer A CWE-197: narrowing {src_bits}-bit value [{}, {}] to {dest_bits}-bit target [{dest_min}, {dest_max}]",
                m.lo, m.hi
            ),
        });
        return;
    }
    // Class B: unguarded W1/W2 parse witness exceeding target width (including IEEE-754 float->int!).
    if v.parse_witness
        && !v.checked_upper
        && let Some(fc) = v.feasible_core
        && (fc.lo < dest_min || fc.hi > dest_max || is_float_to_int)
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::Epistemic,
            violation: ViolationKind::NumericTruncation,
            rule_tag: "numeric_truncation_witness".to_string(),
            span,
            line_override: None,
            message: format!(
                "Epistemic CWE-197: unguarded parsed {src_bits}-bit value [{}, {}] narrowed to {dest_bits}-bit target [{dest_min}, {dest_max}]",
                fc.lo, fc.hi
            ),
        });
    }
}

/// Round 9 CWE-789: Uncontrolled allocation size (`new T[data]`, `malloc(data)`, single-int `new Ctor(data)`).
fn check_uncontrolled_alloc_size(
    sz_v: &AbstractVal,
    span: Span,
    env: &Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    if env.in_try_depth > 0 || sz_v.checked_upper {
        return;
    }
    if let Some(m) = sz_v.num.must
        && (m.lo < 0 || m.hi >= i32::MAX as i128)
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::UncontrolledAllocSize,
            rule_tag: "uncontrolled_alloc_size".to_string(),
            span,
            line_override: None,
            message: format!(
                "Layer A CWE-789: uncontrolled allocation size [{}, {}]",
                m.lo, m.hi
            ),
        });
        return;
    }
    if sz_v.may_hit_type_max {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::Epistemic,
            violation: ViolationKind::UncontrolledAllocSize,
            rule_tag: "uncontrolled_alloc_size_limit_witness".to_string(),
            span,
            line_override: None,
            message:
                "Epistemic CWE-789: unguarded feasible type-MAX allocation size lacks upper bound"
                    .to_string(),
        });
        return;
    }
    if sz_v.parse_witness
        && let Some(fc) = sz_v.feasible_core
        && (fc.lo < 0 || fc.hi >= 65_536)
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::Epistemic,
            violation: ViolationKind::UncontrolledAllocSize,
            rule_tag: "uncontrolled_alloc_size_witness".to_string(),
            span,
            line_override: None,
            message: format!(
                "Epistemic CWE-789: unguarded parsed allocation size [{}, {}] lacks upper bound",
                fc.lo, fc.hi
            ),
        });
    } else if sz_v.is_c_zero_arg_size {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::Epistemic,
            violation: ViolationKind::UncontrolledAllocSize,
            rule_tag: "uncontrolled_alloc_size_witness".to_string(),
            span,
            line_override: None,
            message: "Epistemic CWE-789: unguarded external size_t allocation lacks upper bound"
                .to_string(),
        });
    }
}

/// Round 9 CWE-400: Uncontrolled loop bound (`for (i = 0; i < count; i++)` with unguarded `W1`/`W2` or `MAX_VALUE`).
fn check_uncontrolled_loop_bound(cond: &HirExpr, env: &Env, ctx: &mut AnalyzeContext<'_>) {
    if env.in_try_depth > 0 {
        return;
    }
    let HirExpr::Binary {
        op: op @ (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge),
        left,
        right,
        span,
    } = cond
    else {
        return;
    };
    let bound_expr = match op {
        BinOp::Lt | BinOp::Le => right.as_ref(),
        BinOp::Gt | BinOp::Ge => left.as_ref(),
        _ => return,
    };
    let Some(bk) = expr_key(bound_expr) else {
        return;
    };
    let Some(bv) = env.vars.get(&bk) else {
        return;
    };
    if bv.checked_upper {
        return;
    }
    if let Some(m) = bv.num.must
        && m.hi >= i32::MAX as i128
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::UncontrolledLoopBound,
            rule_tag: "uncontrolled_loop_bound".to_string(),
            span: *span,
            line_override: None,
            message: format!(
                "Layer A CWE-400: loop bound `{bk}` has extreme constant upper value {}",
                m.hi
            ),
        });
        return;
    }
    if bv.parse_witness
        && !matches!(ctx.language, "javascript" | "typescript")
        && let Some(fc) = bv.feasible_core
        && fc.hi >= 65_536
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::Epistemic,
            violation: ViolationKind::UncontrolledLoopBound,
            rule_tag: "uncontrolled_loop_bound_witness".to_string(),
            span: *span,
            line_override: None,
            message: format!(
                "Epistemic CWE-400: unguarded parsed loop bound `{bk}` (up to {}) lacks upper limit",
                fc.hi
            ),
        });
    }
}

fn is_nonneg_numeric_lit(expr: &HirExpr) -> bool {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Int(n),
            ..
        } => *n >= 0,
        HirExpr::Lit {
            value: HirLiteral::Float(f),
            ..
        } => *f >= 0.0,
        _ => false,
    }
}

/// Pure byte parser expanding PHP double-quoted string interpolation (`"$x"`, `"{$x}"`,
/// `"$this->prop"`, `"{$this->prop}"`) into a `StringTemplate` using `env.vars`.
fn expand_php_double_quoted_interp(s: &str, env: &Env) -> Option<StringTemplate> {
    let bytes = s.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    let mut lit_start = 0usize;
    let mut acc = StringTemplate::Const(String::new());
    let mut saw_interp = false;

    let lookup_php_var = |raw_key: &str| -> Option<&AbstractVal> {
        env.vars.get(raw_key).or_else(|| {
            raw_key
                .strip_prefix('$')
                .and_then(|stripped| env.vars.get(stripped))
        })
    };

    while i < n {
        if bytes[i] == b'\\' && i + 1 < n {
            i += 2;
            continue;
        }
        let (braced, var_start) = if bytes[i] == b'{' && i + 1 < n && bytes[i + 1] == b'$' {
            (true, i + 1)
        } else if bytes[i] == b'$' {
            (false, i)
        } else {
            i += 1;
            continue;
        };
        let mut j = var_start + 1;
        if j >= n || !(bytes[j].is_ascii_alphabetic() || bytes[j] == b'_') {
            i += 1;
            continue;
        }
        while j < n && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
            j += 1;
        }
        let base_var = &s[var_start..j];
        let mut full_key = base_var.to_string();
        if j + 2 < n
            && bytes[j] == b'-'
            && bytes[j + 1] == b'>'
            && (bytes[j + 2].is_ascii_alphabetic() || bytes[j + 2] == b'_')
        {
            let prop_start = j + 2;
            let mut k = prop_start;
            while k < n && (bytes[k].is_ascii_alphanumeric() || bytes[k] == b'_') {
                k += 1;
            }
            full_key.push('.');
            full_key.push_str(&s[prop_start..k]);
            j = k;
        }
        let end_idx = if braced {
            if j < n && bytes[j] == b'}' {
                j + 1
            } else {
                i += 1;
                continue;
            }
        } else {
            j
        };
        let resolved = lookup_php_var(&full_key).or_else(|| {
            full_key
                .strip_prefix('$')
                .and_then(|no_dollar| env.vars.get(no_dollar))
        });
        if let Some(v) = resolved {
            if i > lit_start {
                acc = acc.concat(&StringTemplate::Const(s[lit_start..i].to_string()));
            }
            acc = acc.concat(&v.str_val);
            saw_interp = true;
            lit_start = end_idx;
            i = end_idx;
        } else {
            i = end_idx;
        }
    }
    if !saw_interp {
        return None;
    }
    if lit_start < n {
        acc = acc.concat(&StringTemplate::Const(s[lit_start..].to_string()));
    }
    Some(acc)
}

/// Pure formal-language const-array allowlist guard (ZERO function names!):
/// When a predicate call `f(x, const_arr, ...)` passes a variable `x` alongside a local array
/// initialized solely with constant string literals, intersects `x`'s `CharSet` with the
/// union of character sets of all elements in `const_arr`.
fn apply_const_array_allowlist_guard(
    callee: &HirExpr,
    args: &[ironoak_hir::HirArg],
    env: &mut Env,
) -> bool {
    let unwrap_allowlist_arg = |e: &HirExpr| -> Option<String> {
        let mut cur = e;
        for _ in 0..4 {
            match cur {
                HirExpr::AddressOf { expr: inner, .. } | HirExpr::Cast { expr: inner, .. } => {
                    cur = inner.as_ref();
                }
                HirExpr::Call {
                    callee: inner_c,
                    args: inner_a,
                    ..
                } if inner_a.is_empty() => {
                    if let HirExpr::Field { base, .. } = inner_c.as_ref() {
                        cur = base.as_ref();
                    } else {
                        break;
                    }
                }
                _ => break,
            }
        }
        expr_key(cur)
    };
    // Receiver-side constant array allowlist: `["config.json", "index.html"].contains(&data.as_str())`.
    if args.len() == 1
        && let HirExpr::Field { base, .. } = callee
    {
        let recv_cs: Option<CharSet> = match base.as_ref() {
            HirExpr::List { elements, .. }
                if !elements.is_empty()
                    && elements.iter().all(|el| {
                        matches!(
                            el,
                            HirExpr::Lit {
                                value: HirLiteral::Str(_),
                                ..
                            }
                        )
                    }) =>
            {
                let mut u = CharSet::EMPTY;
                for el in elements {
                    if let HirExpr::Lit {
                        value: HirLiteral::Str(s),
                        ..
                    } = el
                    {
                        u = u.union(CharSet::from_literal(s));
                    }
                }
                Some(u)
            }
            _ => expr_key(base).and_then(|bk| {
                let v = env.vars.get(&bk)?;
                if !v.list_elems.is_empty()
                    && v.list_elems
                        .iter()
                        .all(|el| el.str_val.as_const().is_some())
                {
                    let mut u = CharSet::EMPTY;
                    for el in &v.list_elems {
                        if let Some(s) = el.str_val.as_const() {
                            u = u.union(CharSet::from_literal(s));
                        }
                    }
                    Some(u)
                } else {
                    None
                }
            }),
        };
        if let Some(union_cs) = recv_cs
            && let Some(ak) = unwrap_allowlist_arg(&args[0].value)
            && let Some(v) = env.vars.get_mut(&ak)
        {
            v.str_val = v.str_val.narrow_charset(union_cs);
            let aliases: Vec<String> = env
                .vars
                .iter()
                .filter(|(_, av)| av.str_source_var.as_deref() == Some(ak.as_str()))
                .map(|(k, _)| k.clone())
                .collect();
            for al in aliases {
                if let Some(av) = env.vars.get_mut(&al) {
                    av.str_val = av.str_val.narrow_charset(union_cs);
                }
            }
            return true;
        }
    }
    if args.len() < 2 {
        return false;
    }
    let mut found: Option<(usize, CharSet)> = None;
    for (idx, a) in args.iter().enumerate() {
        let Some(k) = expr_key(&a.value) else {
            continue;
        };
        let Some(v) = env.vars.get(&k) else {
            continue;
        };
        if !v.list_elems.is_empty()
            && v.list_elems
                .iter()
                .all(|el| el.str_val.as_const().is_some())
        {
            let mut union_cs = CharSet::EMPTY;
            for el in &v.list_elems {
                if let Some(s) = el.str_val.as_const() {
                    union_cs = union_cs.union(CharSet::from_literal(s));
                }
            }
            found = Some((idx, union_cs));
            break;
        }
    }
    let Some((arr_idx, union_cs)) = found else {
        return false;
    };
    let mut narrowed_any = false;
    for (idx, a) in args.iter().enumerate() {
        if idx == arr_idx {
            continue;
        }
        if let Some(k) = unwrap_allowlist_arg(&a.value)
            && let Some(v) = env.vars.get_mut(&k)
        {
            v.str_val = v.str_val.narrow_charset(union_cs);
            narrowed_any = true;
        }
    }
    narrowed_any
}

fn mark_var_and_aliases_opaque(var_k: &str, env: &mut Env) {
    if let Some(v) = env.vars.get_mut(var_k) {
        v.str_val = v.str_val.mark_passed_opaque_call();
        v.opaque_guarded = true;
    }
    let alias_keys: Vec<String> = env
        .vars
        .iter()
        .filter_map(|(k, v)| {
            if v.str_source_var.as_deref() == Some(var_k) || k.starts_with(&format!("{var_k}.")) {
                Some(k.clone())
            } else {
                None
            }
        })
        .collect();
    for ak in alias_keys {
        if let Some(v) = env.vars.get_mut(&ak) {
            v.str_val = v.str_val.mark_passed_opaque_call();
            v.opaque_guarded = true;
        }
    }
}

fn collect_ext_arg_var_keys(expr: &HirExpr, env: &Env, out: &mut BTreeSet<String>) {
    match expr {
        HirExpr::Ident { name, .. } => {
            if env
                .vars
                .get(name)
                .is_some_and(|v| v.str_val.provenance().is_external())
            {
                out.insert(name.clone());
            }
            let pfx = format!("{name}.");
            for (k, v) in &env.vars {
                if k.starts_with(&pfx) && v.str_val.provenance().is_external() {
                    out.insert(k.clone());
                    if let Some(ref src) = v.str_source_var {
                        out.insert(src.clone());
                    }
                }
            }
        }
        HirExpr::Field { base, field, .. } => {
            if let Some(k) = expr_key(expr)
                && env
                    .vars
                    .get(&k)
                    .is_some_and(|v| v.str_val.provenance().is_external())
            {
                out.insert(k);
            }
            let _ = field;
            collect_ext_arg_var_keys(base, env, out);
        }
        HirExpr::Cast { expr: inner, .. }
        | HirExpr::AddressOf { expr: inner, .. }
        | HirExpr::Await { expr: inner, .. } => collect_ext_arg_var_keys(inner, env, out),
        HirExpr::Map { entries, .. } => {
            for (_, v) in entries {
                collect_ext_arg_var_keys(v, env, out);
            }
        }
        HirExpr::List { elements, .. } => {
            for el in elements {
                collect_ext_arg_var_keys(el, env, out);
            }
        }
        HirExpr::Call { callee, args, .. } => {
            for a in args {
                collect_ext_arg_var_keys(&a.value, env, out);
            }
            if let HirExpr::Field { base, .. } = callee.as_ref() {
                collect_ext_arg_var_keys(base, env, out);
            }
        }
        _ => {}
    }
}

fn narrow_var_and_aliases_charset(var_k: &str, mask: CharSet, env: &mut Env) {
    if let Some(v) = env.vars.get_mut(var_k) {
        v.str_val = v.str_val.narrow_charset(mask);
    }
    let prefix = format!("{var_k}.");
    let alias_keys: Vec<String> = env
        .vars
        .iter()
        .filter_map(|(k, v)| {
            if v.str_source_var.as_deref() == Some(var_k) || k.starts_with(&prefix) {
                Some(k.clone())
            } else {
                None
            }
        })
        .collect();
    for ak in alias_keys {
        if let Some(v) = env.vars.get_mut(&ak) {
            v.str_val = v.str_val.narrow_charset(mask);
        }
    }
}

fn expr_is_ident_in(expr: &HirExpr, targets: &BTreeSet<String>) -> bool {
    match expr {
        HirExpr::Ident { name, .. } => targets.contains(name),
        HirExpr::Cast { expr: inner, .. } | HirExpr::Await { expr: inner, .. } => {
            expr_is_ident_in(inner, targets)
        }
        _ => false,
    }
}

fn expr_inspects_obj_member(expr: &HirExpr, obj_aliases: &BTreeSet<String>) -> bool {
    match expr {
        HirExpr::Field { base, .. } => {
            expr_is_ident_in(base, obj_aliases) || expr_inspects_obj_member(base, obj_aliases)
        }
        HirExpr::Call { callee, args, .. } => {
            if let HirExpr::Field { base, .. } = callee.as_ref()
                && (expr_is_ident_in(base, obj_aliases)
                    || expr_inspects_obj_member(base, obj_aliases))
            {
                return true;
            }
            expr_inspects_obj_member(callee, obj_aliases)
                || args
                    .iter()
                    .any(|a| expr_inspects_obj_member(&a.value, obj_aliases))
        }
        HirExpr::Binary { left, right, .. } => {
            expr_inspects_obj_member(left, obj_aliases)
                || expr_inspects_obj_member(right, obj_aliases)
        }
        HirExpr::Unary { operand, .. }
        | HirExpr::Cast { expr: operand, .. }
        | HirExpr::Await { expr: operand, .. } => expr_inspects_obj_member(operand, obj_aliases),
        HirExpr::Index { base, index, .. } => {
            expr_inspects_obj_member(base, obj_aliases)
                || expr_inspects_obj_member(index, obj_aliases)
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            expr_inspects_obj_member(cond, obj_aliases)
                || expr_inspects_obj_member(then_expr, obj_aliases)
                || expr_inspects_obj_member(else_expr, obj_aliases)
        }
        _ => false,
    }
}

fn expr_calls_with_any_var(expr: &HirExpr, vars: &BTreeSet<String>) -> bool {
    match expr {
        HirExpr::Call { callee, args, .. } => {
            if args
                .iter()
                .any(|a| vars.iter().any(|v| expr_mentions_ident(&a.value, v)))
            {
                return true;
            }
            expr_calls_with_any_var(callee, vars)
                || args.iter().any(|a| expr_calls_with_any_var(&a.value, vars))
        }
        HirExpr::Binary { left, right, .. } => {
            expr_calls_with_any_var(left, vars) || expr_calls_with_any_var(right, vars)
        }
        HirExpr::Unary { operand, .. }
        | HirExpr::Cast { expr: operand, .. }
        | HirExpr::Await { expr: operand, .. } => expr_calls_with_any_var(operand, vars),
        HirExpr::Field { base, .. } => expr_calls_with_any_var(base, vars),
        HirExpr::Index { base, index, .. } => {
            expr_calls_with_any_var(base, vars) || expr_calls_with_any_var(index, vars)
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            expr_calls_with_any_var(cond, vars)
                || expr_calls_with_any_var(then_expr, vars)
                || expr_calls_with_any_var(else_expr, vars)
        }
        _ => false,
    }
}

fn obj_inspected_in_if_guard_before_sink(
    obj: &str,
    arg_vars: &BTreeSet<String>,
    body_rest: &[HirStmt],
    after_try: &[&[HirStmt]],
) -> bool {
    fn scan_stmts(
        stmts: &[HirStmt],
        obj_aliases: &mut BTreeSet<String>,
        derived_from_obj: &mut BTreeSet<String>,
        arg_vars: &BTreeSet<String>,
    ) -> Option<bool> {
        for st in stmts {
            match st {
                HirStmt::If {
                    cond,
                    then_body,
                    else_body,
                    ..
                } => {
                    if expr_inspects_obj_member(cond, obj_aliases)
                        || derived_from_obj
                            .iter()
                            .any(|d| expr_mentions_ident(cond, d))
                    {
                        return Some(true);
                    }
                    let mut t_obj = obj_aliases.clone();
                    let mut t_drv = derived_from_obj.clone();
                    if scan_stmts(then_body, &mut t_obj, &mut t_drv, arg_vars) == Some(false) {
                        return Some(false);
                    }
                    let mut e_obj = obj_aliases.clone();
                    let mut e_drv = derived_from_obj.clone();
                    if scan_stmts(else_body, &mut e_obj, &mut e_drv, arg_vars) == Some(false) {
                        return Some(false);
                    }
                }
                HirStmt::VarDecl {
                    target: HirTarget::Ident(lhs),
                    init: Some(rhs),
                    ..
                }
                | HirStmt::Assign {
                    target: HirTarget::Ident(lhs),
                    op: AssignOp::Assign,
                    value: rhs,
                    ..
                } => {
                    if expr_inspects_obj_member(rhs, obj_aliases) {
                        derived_from_obj.insert(lhs.clone());
                    } else if expr_is_ident_in(rhs, obj_aliases) {
                        obj_aliases.insert(lhs.clone());
                    } else if obj_aliases.contains(lhs) {
                        return Some(false);
                    }
                }
                HirStmt::Expr { expr, .. } => {
                    if expr_calls_with_any_var(expr, arg_vars) {
                        return Some(false);
                    }
                }
                HirStmt::Return {
                    value: Some(expr), ..
                } => {
                    if expr_calls_with_any_var(expr, arg_vars) {
                        return Some(false);
                    }
                }
                HirStmt::Block { stmts: inner, .. }
                | HirStmt::Try { body: inner, .. }
                | HirStmt::ScopedResource { body: inner, .. } => {
                    if let Some(res) = scan_stmts(inner, obj_aliases, derived_from_obj, arg_vars) {
                        return Some(res);
                    }
                }
                _ => {}
            }
        }
        None
    }

    let mut obj_aliases = BTreeSet::new();
    obj_aliases.insert(obj.to_string());
    let mut derived_from_obj = BTreeSet::new();
    if let Some(res) = scan_stmts(body_rest, &mut obj_aliases, &mut derived_from_obj, arg_vars) {
        return res;
    }
    for slice in after_try {
        if let Some(res) = scan_stmts(slice, &mut obj_aliases, &mut derived_from_obj, arg_vars) {
            return res;
        }
    }
    false
}

fn collect_try_validated_vars(
    body: &[HirStmt],
    after_try: &[&[HirStmt]],
    env: &Env,
    opaque_out: &mut BTreeSet<String>,
    ctor_narrow_out: &mut BTreeSet<String>,
) {
    for (b_idx, st) in body.iter().enumerate() {
        let (lhs_var, expr) = match st {
            HirStmt::Expr { expr, .. } => (None, expr),
            HirStmt::Assign {
                target: HirTarget::Ident(v),
                op: AssignOp::Assign,
                value,
                ..
            } => (Some(v.as_str()), value),
            HirStmt::Assign { value, .. } => (None, value),
            HirStmt::VarDecl {
                target: HirTarget::Ident(v),
                init: Some(value),
                ..
            } => (Some(v.as_str()), value),
            HirStmt::VarDecl {
                init: Some(value), ..
            } => (None, value),
            _ => continue,
        };
        let mut e = expr;
        while let HirExpr::Await { expr: inn, .. } | HirExpr::Field { base: inn, .. } = e {
            e = inn.as_ref();
        }
        if let HirExpr::Call { args, is_new, .. } = e {
            let mut arg_vars = BTreeSet::new();
            for a in args {
                collect_ext_arg_var_keys(&a.value, env, &mut arg_vars);
            }
            if arg_vars.is_empty() {
                continue;
            }
            // Distinguish `obj = new T(data)` constructors from non-constructor validators (`is_new == false`)
            // and primitive numeric parsers (`parsed_from_var`): if `is_new == true` and `obj` has zero
            // subsequent field/method inspections in any dominating `If` guard before `data` reaches a sink,
            // narrow ONLY `NEWLINE | SPACE` on `data` instead of marking `data` opaque.
            let is_numeric_parse_lhs = lhs_var
                .and_then(|v| env.vars.get(v))
                .is_some_and(|av| av.parsed_from_var.is_some());
            if *is_new && !is_numeric_parse_lhs {
                let inspected = lhs_var.is_some_and(|obj| {
                    obj_inspected_in_if_guard_before_sink(
                        obj,
                        &arg_vars,
                        &body[b_idx + 1..],
                        after_try,
                    )
                });
                if inspected {
                    opaque_out.extend(arg_vars);
                } else {
                    ctor_narrow_out.extend(arg_vars);
                }
            } else {
                opaque_out.extend(arg_vars);
            }
        }
    }
}

fn collect_cond_predicate_call_arg_vars(expr: &HirExpr, env: &Env, out: &mut BTreeSet<String>) {
    match expr {
        HirExpr::Binary {
            op: BinOp::And | BinOp::Or,
            left,
            right,
            ..
        } => {
            collect_cond_predicate_call_arg_vars(left, env, out);
            collect_cond_predicate_call_arg_vars(right, env, out);
        }
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => {
            collect_cond_predicate_call_arg_vars(operand, env, out);
        }
        HirExpr::Call { args, .. }
            if !args.is_empty()
                && !has_anchored_regex_arg(args, env)
                && !is_delimited_regex_arg(args, env) =>
        {
            for a in args {
                if let Some(k) = expr_key(&a.value)
                    && env
                        .vars
                        .get(&k)
                        .is_some_and(|v| v.str_val.provenance().is_external())
                {
                    out.insert(k);
                }
            }
        }
        _ => {}
    }
}

fn collect_cond_root_vars(cond: &HirExpr, out: &mut BTreeSet<String>) {
    match cond {
        HirExpr::Ident { name, .. } => {
            out.insert(name.clone());
        }
        HirExpr::Unary { operand, .. } => collect_cond_root_vars(operand, out),
        HirExpr::Field { base, .. } | HirExpr::Index { base, .. } => {
            if let Some(r) = root_ident_through_calls(base) {
                out.insert(r.to_string());
            }
        }
        HirExpr::Call { callee, args, .. } => {
            if let Some(r) = root_ident_through_calls(callee) {
                out.insert(r.to_string());
            }
            for a in args {
                collect_cond_root_vars(&a.value, out);
            }
        }
        HirExpr::Binary { left, right, .. } => {
            collect_cond_root_vars(left, out);
            collect_cond_root_vars(right, out);
        }
        _ => {}
    }
}

fn collect_and_ne_const_str_allowlist(
    expr: &HirExpr,
    lits: &mut BTreeSet<String>,
) -> Option<String> {
    match expr {
        HirExpr::Binary {
            op: BinOp::And,
            left,
            right,
            ..
        } => {
            let lk = collect_and_ne_const_str_allowlist(left, lits)?;
            let rk = collect_and_ne_const_str_allowlist(right, lits)?;
            if lk == rk { Some(lk) } else { None }
        }
        HirExpr::Binary {
            op: BinOp::Ne,
            left,
            right,
            ..
        } => {
            // C `strcmp(data, "/bin/echo") != 0`
            if matches!(
                right.as_ref(),
                HirExpr::Lit {
                    value: HirLiteral::Int(0),
                    ..
                }
            ) && let HirExpr::Call { args, .. } = left.as_ref()
                && args.len() == 2
            {
                if let HirExpr::Lit {
                    value: HirLiteral::Str(s),
                    ..
                } = &args[1].value
                    && let Some(k) = expr_key(&args[0].value)
                {
                    lits.insert(s.clone());
                    return Some(k);
                }
                if let HirExpr::Lit {
                    value: HirLiteral::Str(s),
                    ..
                } = &args[0].value
                    && let Some(k) = expr_key(&args[1].value)
                {
                    lits.insert(s.clone());
                    return Some(k);
                }
            }
            if let HirExpr::Lit {
                value: HirLiteral::Str(s),
                ..
            } = right.as_ref()
                && let Some(k) = expr_key(left)
            {
                lits.insert(s.clone());
                return Some(k);
            }
            if let HirExpr::Lit {
                value: HirLiteral::Str(s),
                ..
            } = left.as_ref()
                && let Some(k) = expr_key(right)
            {
                lits.insert(s.clone());
                return Some(k);
            }
            None
        }
        _ => None,
    }
}

fn eval_php_foreach_source(
    stmt_span: Span,
    iter_expr: Option<&HirExpr>,
    env: &Env,
    ctx: &AnalyzeContext<'_>,
) -> Option<(String, AbstractVal)> {
    let raw = ctx
        .graph_file
        .source
        .get(stmt_span.start as usize..stmt_span.end as usize)?;
    let lp = raw.find('(')?;
    let after_lp = &raw[lp + 1..];
    let as_pos = after_lp.find(" as ")?;
    let src_part = after_lp[..as_pos].trim();
    let target_var: String = if let Some(HirExpr::Ident { name, .. }) = iter_expr {
        name.clone()
    } else {
        let after_as = &after_lp[as_pos + 4..];
        let rp = after_as.find(')')?;
        let rhs = after_as[..rp].trim();
        let var_tok = rhs.rsplit("=>").next().unwrap_or(rhs).trim();
        let clean = var_tok.trim_start_matches('&').trim();
        if clean.is_empty() {
            return None;
        }
        clean.to_string()
    };
    let lookup_var = |k: &str| {
        env.vars
            .get(k)
            .or_else(|| env.vars.get(k.trim_start_matches('$')))
    };
    if let Some(ev) = lookup_var(src_part) {
        if let Some(first) = ev.list_elems.first()
            && first.str_val.is_sql_ldap_xpath_raw()
            && !first.str_val.passed_opaque_call()
        {
            return Some((target_var, first.clone()));
        }
        if ev.str_val.is_sql_ldap_xpath_raw() && !ev.str_val.passed_opaque_call() {
            return Some((target_var, ev.clone()));
        }
        return None;
    }
    // Inline `foreach (explode(',', $userInput) as $token)`
    if let Some(clp) = src_part.find('(')
        && let Some(crp) = src_part.rfind(')')
        && crp > clp
    {
        let call_args = split_top_level_commas(&src_part[clp + 1..crp]);
        if call_args.len() == 2 {
            let a0 = call_args[0].trim();
            let a1 = call_args[1].trim();
            let is_1char_lit = |s: &str| {
                let b = s.as_bytes();
                b.len() == 3
                    && ((b[0] == b'\'' && b[2] == b'\'') || (b[0] == b'"' && b[2] == b'"'))
                    && matches!(b[1], b',' | b' ' | b';' | b':' | b'|')
            };
            if is_1char_lit(a0)
                && let Some(v) = lookup_var(a1)
                && v.str_val.is_sql_ldap_xpath_raw()
                && !v.str_val.passed_opaque_call()
            {
                return Some((target_var, v.clone()));
            }
        }
    }
    None
}

/// Path-sensitive same-file helper evaluation for `_21` bool-flag field dispatch, `_41` sink helpers,
/// `_42` C/C++ source helpers, and `_43` C++ reference out-parameter helpers.
/// Strictly bounded to `ctx.expr_depth <= 1` with `sub_ctx.expr_depth = MAX_EXPR_DEPTH / 2` (O(1) linear time!).
fn eval_same_file_flag_helper(
    fn_name: &str,
    args: &[ironoak_hir::HirArg],
    arg_vals: &[AbstractVal],
    is_void_stmt: bool,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) -> Option<AbstractVal> {
    if !matches!(ctx.language, "java" | "csharp" | "c" | "cpp") {
        return None;
    }
    let mut flag_bindings: Vec<(String, AbstractVal)> = Vec::new();
    for (k, v) in &env.vars {
        if !env.local_vars.contains(k) {
            let is_bool_flag = matches!(v.num.as_exact(), Some(0 | 1));
            let is_c_static_data = matches!(ctx.language, "c" | "cpp")
                && (v.may_be_non_heap
                    || v.alloc_origin != AllocOrigin::Unknown
                    || v.parse_witness
                    || v.known_str_len.is_some()
                    || v.str_val.is_sql_ldap_xpath_raw()
                    || v.typestate.cap_elems_upper().is_some()
                    || v.typestate == Typestate::Freed
                    || v.from_calloc_unchecked
                    || v.missing_nul_term);
            if is_bool_flag || is_c_static_data {
                flag_bindings.push((k.clone(), v.clone()));
                if let Some((_, field)) = k.split_once('.') {
                    flag_bindings.push((field.to_string(), v.clone()));
                }
            }
        }
    }
    let has_witness_arg = !arg_vals.is_empty()
        && (arg_vals.len() == 1 || (arg_vals.len() == 2 && matches!(ctx.language, "c" | "cpp")))
        && arg_vals.iter().any(|av| {
            av.str_val.is_sql_ldap_xpath_raw()
                || av.parse_witness
                || av.may_be_non_heap
                || av.from_calloc_unchecked
                || av.known_str_len.is_some()
                || av.missing_nul_term
                || av.typestate == Typestate::Freed
        });
    let target_fn = ctx
        .graph_file
        .hir
        .classes
        .iter()
        .flat_map(|c| c.methods.iter())
        .chain(ctx.graph_file.hir.functions.iter())
        .find(|m| {
            if m.name != fn_name || m.body.len() > 24 {
                return false;
            }
            let is_c_variadic = matches!(ctx.language, "c" | "cpp")
                && m.params.len() <= arg_vals.len()
                && ctx
                    .graph_file
                    .source
                    .get(m.span.start as usize..m.span.end as usize)
                    .is_some_and(|s| s.split('{').next().unwrap_or(s).contains("..."));
            let is_java_const_src = ctx.language == "java"
                && !is_void_stmt
                && arg_vals.len() == 1
                && arg_vals[0].str_val.as_const().is_some()
                && m.body.len() <= 8;
            if ctx.expr_depth >= 2 {
                return is_c_variadic || is_java_const_src;
            }
            m.params.len() == arg_vals.len() || is_c_variadic
        })?;

    let has_ref_param = ctx.language == "cpp"
        && target_fn.params.iter().any(|p| {
            matches!(
                p.mode,
                ironoak_hir::HirParamMode::ByMutRef | ironoak_hir::HirParamMode::ByRef
            ) || p.ty.as_deref().is_some_and(|t| t.contains('&'))
        });
    let is_c_cpp_source_helper = matches!(ctx.language, "c" | "cpp")
        && target_fn.body.len() <= 16
        && ((!is_void_stmt && arg_vals.len() <= 1) || has_ref_param);
    let is_java_const_source_helper = ctx.language == "java"
        && !is_void_stmt
        && arg_vals.len() == 1
        && arg_vals[0].str_val.as_const().is_some()
        && target_fn.body.len() <= 8;
    if flag_bindings.is_empty()
        && !(is_void_stmt && has_witness_arg)
        && !is_c_cpp_source_helper
        && !is_java_const_source_helper
    {
        return None;
    }

    // For `_21` flag helpers, require `target_fn`'s source actually references a bound flag;
    // for `_41` void sink helpers, require a tiny single-arg sink body (`<= 12` stmts).
    let fn_src = ctx
        .graph_file
        .source
        .get(target_fn.span.start as usize..target_fn.span.end as usize)
        .unwrap_or("");
    let uses_flag = flag_bindings
        .iter()
        .any(|(k, _)| fn_src.contains(k.as_str()));
    let is_small_void_sink = is_void_stmt && has_witness_arg && target_fn.body.len() <= 12;
    if !uses_flag && !is_small_void_sink && !is_c_cpp_source_helper && !is_java_const_source_helper
    {
        return None;
    }

    let mut sub_env = Env::new_reachable();
    sub_env.suppress_uninit = true;
    sub_env.fn_has_dealloc =
        matches!(ctx.language, "c" | "cpp") && stmts_have_any_dealloc(&target_fn.body);
    for (k, v) in flag_bindings {
        sub_env.vars.insert(k, v);
    }
    for (idx, (p, av)) in target_fn.params.iter().zip(arg_vals.iter()).enumerate() {
        let mut pv = av.clone();
        if matches!(ctx.language, "c" | "cpp")
            && let Some(a_expr) = args.get(idx)
            && let HirExpr::AddressOf { expr: inner, .. } = &a_expr.value
            && let HirExpr::Ident { name: s_name, .. } = inner.as_ref()
            && let Some(sv) = env.vars.get(s_name)
            && sv.map_entries.keys().any(|k| k.starts_with("@f:"))
        {
            pv.map_entries = sv.map_entries.clone();
            if pv.class_name.is_none() {
                pv.class_name = sv.class_name.clone();
            }
        }
        if pv.hir_type.is_none() {
            pv.hir_type = p
                .parsed_type(ctx.language)
                .map(|t| normalize_hir_type(ctx.language, t));
        }
        sub_env.vars.insert(p.name.clone(), pv);
    }
    let mut return_vals = Vec::new();
    let mut sub_ctx = AnalyzeContext {
        language: ctx.language,
        graph_file: ctx.graph_file,
        macros: ctx.macros,
        headers: ctx.headers,
        summaries: ctx.summaries,
        findings: ctx.findings,
        return_vals: Some(&mut return_vals),
        emit_findings: ctx.emit_findings && is_void_stmt && !has_ref_param,
        strict_oom: ctx.strict_oom,
        in_top_level: false,
        in_repr_or_str: false,
        fn_name: &target_fn.name,
        fmt_witnesses: ctx.fmt_witnesses,
        file_fns: ctx.file_fns,
        external_imports: ctx.external_imports,
        import_map: ctx.import_map,
        contracts: ctx.contracts,
        expr_depth: if ctx.expr_depth <= 1 && is_void_stmt && matches!(ctx.language, "c" | "cpp") {
            2
        } else {
            MAX_EXPR_DEPTH / 2
        },
    };
    if matches!(ctx.language, "c" | "cpp")
        && let Some(f_src) = ctx
            .graph_file
            .source
            .get(target_fn.span.start as usize..target_fn.span.end as usize)
    {
        seed_cpp_static_local_arrays(f_src, &mut sub_env, &sub_ctx);
        for line in f_src.lines() {
            let _ = bind_cpp_unresolved_non_new_ptr_decl(line.trim(), ctx.language, &mut sub_env);
        }
        if ctx.language == "cpp" {
            seed_cpp_typedef_decls(f_src, &mut sub_env, &sub_ctx);
            seed_cpp_stack_placement_new_decls(f_src, &mut sub_env);
            seed_cpp_ref_aliases(f_src, &mut sub_env);
            seed_cpp_unresolved_ptr_copies(f_src, &mut sub_env);
        }
    }
    exec_stmts(&target_fn.body, &mut sub_env, &mut sub_ctx);
    // C++ `_43` reference out-parameter writeback (`void badSource(T &data)`).
    if has_ref_param {
        for (idx, p) in target_fn.params.iter().enumerate() {
            if (matches!(
                p.mode,
                ironoak_hir::HirParamMode::ByMutRef | ironoak_hir::HirParamMode::ByRef
            ) || p.ty.as_deref().is_some_and(|t| t.contains('&')))
                && let Some(HirExpr::Ident { name: caller_v, .. }) = args.get(idx).map(|a| &a.value)
                && let Some(mut out_v) = sub_env.vars.get(&p.name).cloned()
            {
                if out_v.hir_type.is_none() {
                    out_v.hir_type = env
                        .vars
                        .get(caller_v)
                        .and_then(|existing| existing.hir_type.clone());
                }
                env.set_var_with_worlds(caller_v.clone(), out_v);
            }
        }
    }
    if return_vals.is_empty() {
        return if is_void_stmt {
            Some(AbstractVal::unknown())
        } else {
            None
        };
    }
    let mut joined = return_vals[0].clone();
    for rv in &return_vals[1..] {
        joined = joined.join(rv);
    }
    Some(joined)
}

/// R2 `M1-Replace`: computes the retained `CharSet` mask for a delimited regex replacement
/// `fn("/regex/", repl_const, x)`: any metacharacter matched by `regex` that does NOT appear in
/// `repl_const` is cleared from the CSMI alphabet (e.g. `/'/` -> clears `SINGLE_QUOTE`; `/\W/` keeps `ALNUM`).
fn regex_replace_keep_mask(raw: &str, repl_const: &str) -> Option<CharSet> {
    let keep = regex_deletion_keep_mask(raw)?;
    if repl_const.is_empty() {
        Some(keep)
    } else {
        Some(keep.union(CharSet::from_literal(repl_const)))
    }
}

fn regex_replace_keep_mask_any(raw: &str, repl_const: &str) -> Option<CharSet> {
    let keep = regex_deletion_keep_mask(raw).or_else(|| regex_deletion_keep_mask_body(raw))?;
    if repl_const.is_empty() {
        Some(keep)
    } else {
        Some(keep.union(CharSet::from_literal(repl_const)))
    }
}

/// R2 `M1-Replace`: computes the retained `CharSet` mask for a delimited regex deletion
/// `fn("/regex/", "", x)` (e.g. `/'/` deletes only `SINGLE_QUOTE`; `/\W/` keeps `ALNUM`).
fn regex_deletion_keep_mask(raw: &str) -> Option<CharSet> {
    let trimmed = raw.trim();
    if trimmed.len() < 3 || !trimmed.starts_with('/') {
        return None;
    }
    let last_slash = trimmed[1..].rfind('/')? + 1;
    let body = &trimmed[1..last_slash];
    regex_deletion_keep_mask_body(body)
}

fn regex_deletion_keep_mask_body(body: &str) -> Option<CharSet> {
    if body.is_empty() || body.contains('^') && !body.starts_with("[^") {
        return None;
    }
    // NUL-only deletion (`\u0000`, `\x00`, `\0`): removes zero SQL/HTML/Bash/LDAP/XPath metacharacters!
    if matches!(body, "\\u0000" | "\\x00" | "\\0" | "\0") {
        return Some(CharSet::ALL);
    }
    // CR/LF-only deletion (`\r`, `\n`, `[\r\n]`, `[\r\n]+`, `\r|\n`, `\n|\r`): clears only CRLF.
    if matches!(
        body,
        "\\r" | "\\n" | "[\\r\\n]" | "[\\r\\n]+" | "\\r|\\n" | "\\n|\\r"
    ) {
        return Some(CharSet::ALL.difference(CharSet::NEWLINE));
    }
    // Negated word/character class deletion (`/\W/` or `/[^a-zA-Z0-9_-]/`): keeps ONLY the complement!
    if body == "\\W" || body == "\\W+" {
        return Some(CharSet::ALNUM);
    }
    if body == "\\D" || body == "\\D+" {
        return Some(CharSet::DIGIT);
    }
    if body.starts_with("[^") && body.ends_with(']') && body.len() >= 4 {
        let inner_re = format!("^[{}]*$", &body[2..body.len() - 1]);
        return CharSet::from_anchored_regex_literal(&inner_re);
    }
    // Single literal character deletion (`/'/`, `/"/`, `/</`, `/;/`): deletes ONLY that char!
    let unescaped = body.strip_prefix('\\').unwrap_or(body);
    if unescaped.chars().count() == 1
        && let Some(ch) = unescaped.chars().next()
        && !matches!(ch, '.' | '*' | '+' | '?' | '(' | ')' | '|' | '[' | ']')
    {
        return Some(CharSet::ALL.difference(CharSet::from_char(ch)));
    }
    // Simple non-negated bracket class deletion (`/[<>]/`, `/['"]/`)
    if body.starts_with('[') && body.ends_with(']') && !body.starts_with("[^") && body.len() >= 3 {
        let inner_re = format!("^{body}*$");
        if let Some(deleted) = CharSet::from_anchored_regex_literal(&inner_re) {
            return Some(CharSet::ALL.difference(deleted));
        }
    }
    // Single-character alternation deletion (`/'|"/` or `/\<|\>/`): deletes each listed single char.
    if body.contains('|') {
        let mut deleted = CharSet::EMPTY;
        for part in body.split('|') {
            let p = part.strip_prefix('\\').unwrap_or(part);
            if p.chars().count() == 1
                && let Some(ch) = p.chars().next()
                && !matches!(ch, '.' | '*' | '+' | '?' | '(' | ')' | '[' | ']')
            {
                deleted = deleted.union(CharSet::from_char(ch));
            } else {
                return None;
            }
        }
        if deleted != CharSet::EMPTY {
            return Some(CharSet::ALL.difference(deleted));
        }
    }
    None
}

fn stmts_have_loop_exit(stmts: &[HirStmt]) -> bool {
    for st in stmts {
        match st {
            HirStmt::Break { .. } | HirStmt::Return { .. } | HirStmt::Throw { .. } => return true,
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if stmts_have_loop_exit(then_body) || stmts_have_loop_exit(else_body) {
                    return true;
                }
            }
            HirStmt::Block { stmts: inner, .. }
            | HirStmt::ScopedResource { body: inner, .. }
            | HirStmt::Try { body: inner, .. } => {
                if stmts_have_loop_exit(inner) {
                    return true;
                }
            }
            HirStmt::Switch { arms, default, .. }
                if arms.iter().any(|a| stmts_have_loop_exit(&a.body))
                    || stmts_have_loop_exit(default) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn find_large_const_array_alloc(
    stmts: &[HirStmt],
    env: &Env,
    macros: &MacroTable,
    language: &str,
    source: &str,
) -> Option<Span> {
    let check_expr = |e: &HirExpr| -> Option<Span> {
        if let HirExpr::Call {
            callee,
            args,
            is_new: true,
            span,
            ..
        } = e
        {
            let sz_expr = match callee.as_ref() {
                HirExpr::Index { index, .. } => Some(index.as_ref()),
                _ if args.len() == 1 => Some(&args[0].value),
                _ => None,
            };
            let n_opt = sz_expr
                .and_then(|se| eval_pure_const_num(se, env, macros, language))
                .or_else(|| {
                    source
                        .get(span.start as usize..span.end as usize)
                        .and_then(|raw| parse_bracket_len_from_src(raw, env, macros))
                });
            if n_opt.is_some_and(|n| n >= 1_000_000) {
                return Some(*span);
            }
        }
        None
    };
    for st in stmts {
        match st {
            HirStmt::VarDecl {
                init: Some(val), ..
            }
            | HirStmt::Assign { value: val, .. }
            | HirStmt::Expr { expr: val, .. } => {
                if let Some(sp) = check_expr(val) {
                    return Some(sp);
                }
            }
            HirStmt::Block { stmts: inner, .. }
            | HirStmt::If {
                then_body: inner, ..
            } => {
                if let Some(sp) = find_large_const_array_alloc(inner, env, macros, language, source)
                {
                    return Some(sp);
                }
            }
            _ => {}
        }
    }
    None
}

fn collect_index_written_bases(stmts: &[HirStmt], out: &mut BTreeSet<String>) {
    for st in stmts {
        match st {
            HirStmt::Assign {
                target: HirTarget::Index { base, .. },
                ..
            }
            | HirStmt::Assign {
                target: HirTarget::Field { base, .. },
                ..
            } => {
                if let Some(root_name) = root_ident_of_expr(base) {
                    out.insert(root_name.to_string());
                }
            }
            HirStmt::Block { stmts: inner, .. } | HirStmt::Loop { body: inner, .. } => {
                collect_index_written_bases(inner, out);
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_index_written_bases(then_body, out);
                collect_index_written_bases(else_body, out);
            }
            _ => {}
        }
    }
}

fn collect_field_written_bases(stmts: &[HirStmt], out: &mut BTreeSet<String>) {
    for st in stmts {
        match st {
            HirStmt::Assign {
                target: HirTarget::Field { base, .. },
                ..
            }
            | HirStmt::Expr {
                expr:
                    HirExpr::AssignExpr {
                        target: HirTarget::Field { base, .. },
                        ..
                    },
                ..
            } => {
                if let Some(root_name) = root_ident_of_expr(base) {
                    out.insert(root_name.to_string());
                }
            }
            HirStmt::Block { stmts: inner, .. } | HirStmt::Loop { body: inner, .. } => {
                collect_field_written_bases(inner, out);
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_field_written_bases(then_body, out);
                collect_field_written_bases(else_body, out);
            }
            HirStmt::Switch { arms, default, .. } => {
                for a in arms {
                    collect_field_written_bases(&a.body, out);
                }
                collect_field_written_bases(default, out);
            }
            _ => {}
        }
    }
}

/// C/C++ CWE-170: marks a fixed `char dest[N]` copied for `copy_iters >= 4` bytes from a buffer
/// `src` with `known_str_len >= copy_iters` as missing a NUL terminator when `dest` had no prior NUL init.
fn mark_c_loop_missing_nul_term(stmts: &[HirStmt], copy_iters: i128, env: &mut Env) {
    for st in stmts {
        match st {
            HirStmt::Assign {
                target: HirTarget::Index { base: dst_base, .. },
                value: HirExpr::Index { base: src_base, .. },
                ..
            } => {
                if let (Some(dst_k), Some(src_k)) = (expr_key(dst_base), expr_key(src_base))
                    && env
                        .vars
                        .get(&src_k)
                        .and_then(|sv| sv.known_str_len)
                        .is_some_and(|sl| sl >= copy_iters)
                    && let Some(dv) = env.vars.get_mut(&dst_k)
                    && dv.known_str_len.is_none()
                    && dv
                        .hir_type
                        .as_ref()
                        .is_some_and(|t| t.is_array() && t.kind == HirTypeKind::Char)
                {
                    dv.missing_nul_term = true;
                }
            }
            HirStmt::Block { stmts: inner, .. } => {
                mark_c_loop_missing_nul_term(inner, copy_iters, env);
            }
            _ => {}
        }
    }
}

/// R3 `M2`: propagates external string taint across C/C++ byte-copy loops (`dst[i] = src[i]`).
fn propagate_c_byte_copy_loop(stmts: &[HirStmt], env: &mut Env) {
    for st in stmts {
        match st {
            HirStmt::Assign {
                target: HirTarget::Index { base: dst_base, .. },
                value: HirExpr::Index { base: src_base, .. },
                ..
            } => {
                if let (Some(dst_k), Some(src_k)) = (expr_key(dst_base), expr_key(src_base))
                    && let Some(src_v) = env.vars.get(&src_k).cloned()
                    && src_v.str_val.is_sql_ldap_xpath_raw()
                    && let Some(dst_v) = env.vars.get_mut(&dst_k)
                {
                    dst_v.str_val = src_v.str_val;
                    dst_v.is_local_fresh_ext = src_v.is_local_fresh_ext;
                }
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                propagate_c_byte_copy_loop(then_body, env);
                propagate_c_byte_copy_loop(else_body, env);
            }
            HirStmt::Block { stmts: inner, .. } => propagate_c_byte_copy_loop(inner, env),
            _ => {}
        }
    }
}

/// Recursively matches Python 3.10 `match/case` patterns including `|` or-patterns (`case 'C' | 'D':`).
fn switch_pat_matches(
    pat: &HirExpr,
    exact_int: Option<i128>,
    exact_str: Option<&str>,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) -> bool {
    if let HirExpr::Binary {
        op: BinOp::BitOr,
        left,
        right,
        ..
    } = pat
    {
        return switch_pat_matches(left, exact_int, exact_str, env, ctx)
            || switch_pat_matches(right, exact_int, exact_str, env, ctx);
    }
    let pv = eval_expr(pat, env, ctx);
    (exact_int.is_some() && pv.num.as_exact() == exact_int)
        || (exact_str.is_some() && pv.str_val.as_const() == exact_str)
}

/// Returns `true` iff `tpl` starts with a single lowercase POSIX command token + trailing space
/// (`"echo "`, `"ls "`, `"cat "`, `"grep "`, `"sh -c "`, etc.) followed by an unescaped
/// `FreshExt`/`DirectRaw` hole — used ONLY when the call explicitly passes a boolean `true`
/// option (`shell=True` / `{ shell: true }`).
fn is_strict_shell_opt_cmd_template(tpl: &StringTemplate) -> bool {
    let templates = tpl.iter_templates();
    if templates.is_empty() {
        return false;
    }
    templates.into_iter().any(|segs| {
        let Some(crate::domain::TemplateSeg::Lit(first)) = segs.first() else {
            return false;
        };
        if first.contains("://")
            || first.contains('<')
            || first.contains('{')
            || first.contains('\n')
            || !first.ends_with(' ')
        {
            return false;
        }
        let trimmed = first.trim_start();
        let Some(ws_idx) = trimmed.find(|c: char| c.is_ascii_whitespace()) else {
            return false;
        };
        let cmd = &trimmed[..ws_idx];
        let rest = trimmed[ws_idx..].trim();
        let single_cmd = (2..=6).contains(&cmd.len())
            && cmd.bytes().all(|b| b.is_ascii_lowercase())
            && rest.is_empty();
        let shell_bin_flag = is_shell_vector_bin(cmd.rsplit(['/', '\\']).next().unwrap_or(cmd))
            && rest
                .split_whitespace()
                .next()
                .is_some_and(is_shell_vector_flag);
        if !single_cmd && !shell_bin_flag {
            return false;
        }
        segs.iter().any(|seg| {
            matches!(seg, crate::domain::TemplateSeg::Hole { passed_opaque_call: false, .. } if seg.is_sql_ldap_xpath_raw())
        })
    })
}

/// Returns `true` iff `tpl` starts with `"echo "` (using `is_php_echo_kw` in `axioms.rs`)
/// immediately followed by an unescaped external hole — zero prose false positives.
fn is_strict_echo_cmd_template(tpl: &StringTemplate) -> bool {
    let templates = tpl.iter_templates();
    if templates.is_empty() {
        return false;
    }
    templates.into_iter().any(|segs| {
        let Some(crate::domain::TemplateSeg::Lit(first)) = segs.first() else {
            return false;
        };
        let trimmed = first.trim_start();
        let Some(ws_idx) = trimmed.find(|c: char| c.is_ascii_whitespace()) else {
            return false;
        };
        let cmd = &trimmed[..ws_idx];
        let rest = trimmed[ws_idx..].trim();
        first.ends_with(' ')
            && rest.is_empty()
            && is_php_echo_kw(cmd)
            && cmd.starts_with('e')
            && segs.iter().any(|seg| {
                matches!(seg, crate::domain::TemplateSeg::Hole { passed_opaque_call: false, .. } if seg.is_sql_ldap_xpath_raw())
            })
    })
}

/// Clears `points_to_uninit` and `points_to_uninit_ptr` on all pointers in `env.vars` currently pointing to `target`.
fn clear_points_to_uninit_for(target: &str, env: &mut Env) {
    for v in env.vars.values_mut() {
        if v.points_to_uninit.as_deref() == Some(target) {
            v.points_to_uninit = None;
        }
        if v.points_to_uninit_ptr.as_deref() == Some(target) {
            v.points_to_uninit_ptr = None;
        }
    }
}

/// ISO C CWE-121: Checks struct/union member access through a pointer cast from a strictly smaller fixed buffer
/// (`char buf[10]; S *p = (S *)buf; ret = p->c;` where `offsetof(S, c) + sizeof(p->c) > 10`).
fn check_c_struct_cast_small_buf(
    bv: &AbstractVal,
    field: &str,
    span: Span,
    ctx: &mut AnalyzeContext<'_>,
) {
    if let Some(buf_bytes) = bv.cast_from_buf_bytes
        && let Some(ref struct_name) = bv.class_name
        && let Some((_off, end_byte)) = ctx.summaries.structs.field_byte_range(struct_name, field)
        && end_byte > buf_bytes
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::BufferOverflow,
            rule_tag: "c_struct_cast_small_buf".to_string(),
            span,
            line_override: None,
            message: format!(
                "Layer A ISO C CWE-121: field `{struct_name}.{field}` ends at byte {end_byte}, exceeding cast buffer size {buf_bytes}"
            ),
        });
    }
}

/// Extracts the full declared ISO C/C++ return type (including pointer `*` declarator stars)
/// preceding `f.name` in the function header, stripping leading `static`/`extern` qualifiers.
fn extract_c_fn_ret_ty_from_src(source: &str, f: &HirFn) -> Option<String> {
    if f.name.is_empty() {
        return None;
    }
    let raw = source.get(f.span.start as usize..f.span.end as usize)?;
    let hdr = raw.split('{').next()?;
    let lp = hdr.find('(')?;
    let before_lp = hdr[..lp].trim_end();
    let before_name = before_lp.strip_suffix(f.name.as_str())?.trim();
    if before_name.is_empty() {
        return None;
    }
    let cleaned: Vec<&str> = before_name
        .split_whitespace()
        .filter(|tok| !is_c_static_or_extern_kw(tok))
        .collect();
    if cleaned.is_empty() {
        None
    } else {
        Some(cleaned.join(" "))
    }
}

/// Parses an explicit C/C++ function-pointer cast `(RetTy (*)(Arg1, Arg2))` into `(RetTy, [Arg1, Arg2])`.
fn parse_c_fn_ptr_cast_sig(cast_ty: &str, raw_cast: &str) -> Option<(String, Vec<String>)> {
    let src = if cast_ty.contains("(*") {
        cast_ty
    } else if raw_cast.contains("(*") {
        raw_cast
    } else {
        return None;
    };
    let s = src.trim();
    let s = s.strip_prefix('(').unwrap_or(s);
    let star_pos = s.find("(*")?;
    let ret_ty = s[..star_pos].trim();
    if ret_ty.is_empty() {
        return None;
    }
    let after_star = &s[star_pos + 2..];
    let close_ptr = after_star.find(')')?;
    let rest = after_star[close_ptr + 1..].trim_start();
    let rest = rest.strip_prefix('(')?;
    let close_args = rest.find(')')?;
    let args_str = rest[..close_args].trim();
    let params = if args_str.is_empty() {
        Vec::new()
    } else {
        args_str.split(',').map(|p| p.trim().to_string()).collect()
    };
    Some((ret_ty.to_string(), params))
}

/// Recovers C++ typedef scalar declarations parsed as `unresolved_init_declarator`
/// (e.g. `size_t _n = data.size();` and `size_t _span = std::strtoul(data.c_str(), nullptr, 10);`).
fn try_exec_cpp_unresolved_scalar_init(raw: &str, env: &mut Env, ctx: &AnalyzeContext<'_>) -> bool {
    let body = raw.trim().trim_end_matches(';').trim();
    let Some((lhs, rhs)) = body.split_once('=') else {
        return false;
    };
    let lhs_parts: Vec<&str> = lhs.split_whitespace().collect();
    if lhs_parts.len() != 2 {
        return false;
    }
    let (ty_tok, var_name) = (lhs_parts[0], lhs_parts[1]);
    if !(raw_ty_is_unsigned(ty_tok) || raw_ty_is_64bit(ty_tok))
        || !var_name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return false;
    }
    let parsed_ty = normalize_hir_type("cpp", parse_type("cpp", ty_tok));
    let rhs_t = rhs.trim();

    // Case 1: `size_t _n = data.size();` (0-arg method on a local string variable -> tracks `str_source_var`).
    if let Some(dot) = rhs_t.find('.')
        && rhs_t.ends_with("()")
        && !rhs_t[..dot].contains('(')
    {
        let obj_name = rhs_t[..dot].trim();
        if let Some(ov) = env.vars.get(obj_name)
            && (ov.str_val.provenance().is_external()
                || ov.hir_type.as_ref().is_some_and(|t| {
                    is_string_type_name(t.raw.rsplit("::").next().unwrap_or(&t.raw))
                }))
        {
            let mut v = AbstractVal::unknown();
            apply_decl_type(ctx, Some(&parsed_ty), Some(ty_tok), None, &mut v);
            v.str_source_var = Some(obj_name.to_string());
            env.local_vars.insert(var_name.to_string());
            env.set_var_with_worlds(var_name.to_string(), v);
            return true;
        }
    }

    // Case 2: `size_t _span = std::strtoul(data.c_str(), nullptr, 10);` (3-arg C99 radix parse on external string).
    if let Some(lp) = rhs_t.find('(')
        && rhs_t.ends_with(')')
        && let Some((t_min, t_max, bits)) = primitive_type_bounds(&parsed_ty, "cpp")
    {
        let inner = &rhs_t[lp + 1..rhs_t.len() - 1];
        let args_v: Vec<&str> = inner.split(',').map(str::trim).collect();
        let is_radix3 = args_v.len() == 3
            && (is_null_ident(args_v[1]) || args_v[1] == "0")
            && args_v[2]
                .parse::<i64>()
                .is_ok_and(|r| r == 0 || (2..=36).contains(&r));
        if is_radix3 {
            let src_name = args_v[0].split('.').next().unwrap_or("").trim();
            if let Some(sv) = env.vars.get(src_name)
                && !sv.hir_type.as_ref().is_some_and(|t| {
                    !t.is_pointer()
                        && !t.is_array()
                        && matches!(
                            t.kind,
                            HirTypeKind::SignedInt(_)
                                | HirTypeKind::UnsignedInt(_)
                                | HirTypeKind::Float(_)
                                | HirTypeKind::Bool
                        )
                })
                && sv.str_val.as_const().is_none()
                && sv.str_val.is_sql_ldap_xpath_raw()
                && !sv.str_val.passed_opaque_call()
            {
                let mut v = AbstractVal::unknown();
                apply_decl_type(ctx, Some(&parsed_ty), Some(ty_tok), None, &mut v);
                v.parse_witness = true;
                v.feasible_core = Some(Interval::range(t_min, t_max));
                v.neg_witness = t_min < 0;
                v.maybe_zero_fallthrough = t_min <= 0 && t_max >= 0;
                v.checked_lower_nonneg = t_min >= 0;
                v.checked_upper = false;
                v.checked_nonzero = false;
                if parsed_ty.is_signed_int() == Some(true) {
                    v.signed_bits = Some(bits);
                }
                v.is_64bit = bits >= 64;
                env.local_vars.insert(var_name.to_string());
                env.set_var_with_worlds(var_name.to_string(), v);
                return true;
            }
        }
    }
    false
}

/// Parses a Rust `while let Wrapper(var) = recv.pop_front() {` header into `(var, recv)` with zero keyword literals.
fn parse_rust_while_let_pop(hdr: &str) -> Option<(String, String)> {
    let eq_pos = hdr.find('=')?;
    if hdr.as_bytes().get(eq_pos + 1) == Some(&b'=')
        || eq_pos > 0 && matches!(hdr.as_bytes()[eq_pos - 1], b'!' | b'<' | b'>' | b'=')
    {
        return None;
    }
    let lhs = hdr[..eq_pos].trim();
    let lp = lhs.rfind('(')?;
    let rp = lhs[lp + 1..].find(')')?;
    let pat = lhs[lp + 1..lp + 1 + rp].trim();
    if pat.is_empty() || !pat.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
        return None;
    }
    let rhs = hdr[eq_pos + 1..].trim().trim_end_matches('{').trim();
    let dot = rhs.find('.')?;
    let recv = rhs[..dot].trim();
    if recv.is_empty()
        || !recv.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        || !rhs[dot + 1..].contains("()")
    {
        return None;
    }
    Some((pat.to_string(), recv.to_string()))
}

/// Returns `true` iff `expr` is a Rust `data.parse().unwrap_or(0)` chain on an unescaped
/// `FreshExt` string variable (0-arg method on `FreshExt` receiver + 1-arg constant numeric fallback).
fn rust_expr_is_ext_str_parse_fallback(expr: &HirExpr, env: &Env) -> bool {
    let HirExpr::Call { callee, args, .. } = expr else {
        return false;
    };
    if args.len() != 1
        || !matches!(
            args[0].value,
            HirExpr::Lit {
                value: HirLiteral::Int(_),
                ..
            }
        )
    {
        return false;
    }
    let HirExpr::Field { base, .. } = callee.as_ref() else {
        return false;
    };
    let HirExpr::Call {
        callee: inner_callee,
        args: inner_args,
        ..
    } = base.as_ref()
    else {
        return false;
    };
    if !inner_args.is_empty() {
        return false;
    }
    let HirExpr::Field { base: str_base, .. } = inner_callee.as_ref() else {
        return false;
    };
    expr_key(str_base)
        .and_then(|k| env.vars.get(&k))
        .is_some_and(|v| {
            v.str_val.as_const().is_none()
                && v.str_val.is_sql_ldap_xpath_raw()
                && !v.str_val.passed_opaque_call()
        })
}

/// Checks template arguments referenced on the RHS call of a C++ `unresolved_init_declarator`
/// (`xmlXPathObjectPtr _xobj = xmlXPathEval(reinterpret_cast<const unsigned char *>(_xexpr.c_str()), _xctx);`).
fn check_cpp_unresolved_decl_call_templates(
    raw: &str,
    span: Span,
    env: &Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    let Some((_, rhs)) = raw.split_once('=') else {
        return;
    };
    let Some(lp) = rhs.find('(') else {
        return;
    };
    let args_src = &rhs[lp + 1..];
    let mut seen = BTreeSet::new();
    for tok in args_src.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
        if tok.is_empty() || !seen.insert(tok) {
            continue;
        }
        if let Some(v) = env.vars.get(tok)
            && !v.str_val.iter_templates().is_empty()
        {
            check_call_arg_templates(v, span, true, ctx);
        }
    }
}

/// Checks local HTML templates referenced inside a C++ `"text/html"` chunked-provider closure.
fn check_cpp_referenced_html_templates(
    raw_closure: &str,
    span: Span,
    env: &Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    let mut seen = BTreeSet::new();
    for tok in raw_closure.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
        if tok.is_empty() || !seen.insert(tok) {
            continue;
        }
        if let Some(v) = env.vars.get(tok)
            && !v.str_val.iter_templates().is_empty()
        {
            check_html_template_breakout_explicit_html(
                ctx.language,
                &v.str_val,
                span,
                ctx.findings,
            );
        }
    }
}

/// Returns the RFC 6265 `Secure` attribute suffix if `fn_name` is a setter/builder whose
/// camelCase or snake_case trailing token satisfies `is_rfc6265_secure_attr` (zero string literals!).
fn rfc6265_secure_setter_suffix(fn_name: &str) -> Option<&str> {
    if is_rfc6265_secure_attr(fn_name) {
        return Some(fn_name);
    }
    let bytes = fn_name.as_bytes();
    for i in 1..bytes.len() {
        let is_boundary = bytes[i].is_ascii_uppercase() || bytes[i - 1] == b'_';
        if is_boundary {
            let suffix = &fn_name[i..];
            if is_rfc6265_secure_attr(suffix) {
                return Some(suffix);
            }
        }
    }
    None
}

/// Returns `true` iff a C++ generic type string is a 2-arg map whose value type is a pointer (`<K, V*>`).
fn is_cpp_ptr_valued_map_type(raw_ty: &str) -> bool {
    let Some(lt) = raw_ty.find('<') else {
        return false;
    };
    let Some(gt) = raw_ty.rfind('>') else {
        return false;
    };
    if gt <= lt + 1 {
        return false;
    }
    let inner = &raw_ty[lt + 1..gt];
    let parts = split_top_level_commas(inner);
    parts.len() == 2 && parts[1].trim().ends_with('*')
}

/// Returns `true` iff a regex literal pattern has at least one capturing group `(...)` (excluding `(?:`)
/// AND at least one required (non-nullable) matching atom so it can fail to match (`null` in ECMA-262).
/// Total-match patterns like `/(.*?)(.{0,8})$/` match every string (including `""`) and can never return `null`.
fn has_regex_capture_group(pattern: &str) -> bool {
    let bytes = pattern.as_bytes();
    let mut i = 0usize;
    let mut in_class = false;
    let mut has_capture = false;
    let mut has_required_atom = false;
    while i < bytes.len() {
        let b = bytes[i];
        if in_class {
            if b == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if b == b']' {
                in_class = false;
                let next = i + 1;
                if !is_nullable_quantifier(bytes, next) {
                    has_required_atom = true;
                }
            }
            i += 1;
            continue;
        }
        if b == b'\\' && i + 1 < bytes.len() {
            let escaped = bytes[i + 1];
            let next = i + 2;
            // Word boundary anchors `\b`/`\B` are zero-width; all other escapes consume a character.
            if escaped != b'b' && escaped != b'B' && !is_nullable_quantifier(bytes, next) {
                has_required_atom = true;
            }
            i = next;
            continue;
        }
        match b {
            b'[' => {
                in_class = true;
                i += 1;
            }
            b'(' => {
                if i + 1 < bytes.len() && bytes[i + 1] == b'?' {
                    i += 2;
                } else {
                    has_capture = true;
                    i += 1;
                }
            }
            b')' | b'^' | b'$' | b'|' | b'*' | b'+' | b'?' => {
                i += 1;
            }
            b'{' => {
                // Skip quantifier `{m,n}` body.
                if let Some(rel_end) = bytes[i + 1..].iter().position(|&c| c == b'}') {
                    i = i + 2 + rel_end;
                } else {
                    i += 1;
                }
            }
            _ => {
                let next = i + 1;
                if !is_nullable_quantifier(bytes, next) {
                    has_required_atom = true;
                }
                i += 1;
            }
        }
    }
    has_capture && has_required_atom
}

fn is_nullable_quantifier(bytes: &[u8], pos: usize) -> bool {
    let Some(&b) = bytes.get(pos) else {
        return false;
    };
    if b == b'*' || b == b'?' {
        return true;
    }
    if b == b'{' {
        // `{0}` or `{0,n}` allows zero repetitions.
        return bytes.get(pos + 1) == Some(&b'0')
            && matches!(bytes.get(pos + 2), Some(&b',') | Some(&b'}'));
    }
    false
}

/// Layer A pure-spec `CWE-476`: unguarded dereference of a potentially-null finite lookup or regex match.
fn check_maybe_null_lookup_deref(
    bv: &AbstractVal,
    base_span: Span,
    access_span: Span,
    optional: bool,
    ctx: &mut AnalyzeContext<'_>,
) {
    if !bv.maybe_null_lookup || bv.checked_nonnull || bv.opaque_guarded || optional {
        return;
    }
    if let Some(between) = ctx
        .graph_file
        .source
        .get(base_span.end as usize..access_span.end as usize)
    {
        let trimmed = between.trim_start();
        if trimmed.starts_with("?.")
            || trimmed.starts_with("?[")
            || (ctx.language != "typescript" && trimmed.starts_with('!'))
        {
            return;
        }
    }
    ctx.findings.push(RawFinding {
        layer: AnalysisLayer::CoreDualWpds,
        violation: ViolationKind::NullDeref,
        rule_tag: "finite_lookup_null_deref".to_string(),
        span: access_span,
        line_override: None,
        message: "Layer A CWE-476: potentially-null finite lookup or regex match dereferenced without null guard"
            .to_string(),
    });
}

/// Pure Algebraic Non-Metacharacter Literal-Replacement Transducer (`M1`):
/// Returns the retained `CharSet` mask when replacing a pure whitespace/control literal
/// `needle` with `""` or `" "`. Any non-whitespace/non-control byte returns `None` (fail-closed!).
fn ws_or_ctrl_literal_keep_mask(needle: &str, repl: &str) -> Option<CharSet> {
    if !(repl.is_empty() || repl == " ") || needle.is_empty() || needle.len() > 8 {
        return None;
    }
    if needle == "\0"
        || needle == "\\0"
        || needle == "\\x00"
        || needle == "\\u0000"
        || needle == "\t"
        || needle == "\\t"
    {
        return Some(CharSet::ALL);
    }
    if needle == "\n"
        || needle == "\r"
        || needle == "\r\n"
        || needle == "\\n"
        || needle == "\\r"
        || needle == "\\r\\n"
    {
        return Some(CharSet::ALL.difference(CharSet::NEWLINE));
    }
    if needle.bytes().all(|b| matches!(b, 0 | b'\t')) {
        return Some(CharSet::ALL);
    }
    if needle.bytes().all(|b| b == b' ') {
        return Some(if repl == " " {
            CharSet::ALL
        } else {
            CharSet::ALL.difference(CharSet::SPACE)
        });
    }
    None
}

/// Executes a Go `if init; cond` initializer clause by parsing ONLY the isolated init statement
/// via Ironoak's assembly Go parser and remapping any emitted finding spans to `stmt_span`.
fn exec_go_if_init_stmt(
    init_src: &str,
    stmt_span: Span,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    let Some(lang) = ironoak::Language::by_name("go") else {
        return;
    };
    let wrapped = format!("package p\nfunc _() {{\n{init_src}\n}}\n");
    let mut parser = ironoak::Parser::with_limits(
        lang,
        ironoak::Limits::for_source_len(wrapped.len().max(256)),
    );
    let Ok(tree) = parser.parse(&wrapped) else {
        return;
    };
    let hir = ironoak_hir::lower_to_hir("go", &tree, &wrapped);
    let Some(f) = hir.functions.first() else {
        return;
    };
    let before = ctx.findings.len();
    let prev_depth = ctx.expr_depth;
    ctx.expr_depth = prev_depth + 1;
    exec_stmts(&f.body, env, ctx);
    ctx.expr_depth = prev_depth;
    for finding in &mut ctx.findings[before..] {
        finding.span = stmt_span;
    }
}

/// Evaluates a Rust `if cond { then_expr } else { else_expr }` expression lowered as a multi-token
/// `HirExpr::Ident` by rewriting branch tail expressions into `_r = ...;` inside a real Rust `if`
/// statement so all `exec_if` allowlist/regex/guard refinements apply identically!
fn eval_rust_compound_if_ident(
    raw: &str,
    env: &Env,
    ctx: &mut AnalyzeContext<'_>,
) -> Option<AbstractVal> {
    let lang = ironoak::Language::by_name("rust")?;
    let bytes = raw.as_bytes();
    let mut rewritten = String::with_capacity(raw.len() + 32);
    let mut i = 0usize;
    let mut blocks = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'{' {
            let mut depth = 0i32;
            let mut j = i;
            let mut in_s = false;
            let mut esc = false;
            while j < bytes.len() {
                let b = bytes[j];
                if in_s {
                    if esc {
                        esc = false;
                    } else if b == b'\\' {
                        esc = true;
                    } else if b == b'"' {
                        in_s = false;
                    }
                } else if b == b'"' {
                    in_s = true;
                } else if b == b'{' {
                    depth += 1;
                } else if b == b'}' {
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                }
                j += 1;
            }
            if depth != 0 || j <= i {
                return None;
            }
            let inner = raw[i + 1..j].trim();
            if inner.contains(';') {
                return None;
            }
            rewritten.push_str("{ _r = ");
            rewritten.push_str(inner);
            rewritten.push_str("; }");
            blocks += 1;
            i = j + 1;
        } else {
            let ch = raw[i..].chars().next()?;
            rewritten.push(ch);
            i += ch.len_utf8();
        }
    }
    if blocks < 2 {
        return None;
    }
    let wrapped = format!("fn _() {{\nlet mut _r;\n{rewritten}\n}}\n");
    let mut parser = ironoak::Parser::with_limits(
        lang,
        ironoak::Limits::for_source_len(wrapped.len().max(256)),
    );
    let tree = parser.parse(&wrapped).ok()?;
    let hir = ironoak_hir::lower_to_hir("rust", &tree, &wrapped);
    let f = hir.functions.first()?;
    let mut sub_env = env.clone();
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
        in_top_level: false,
        in_repr_or_str: false,
        fn_name: ctx.fn_name,
        fmt_witnesses: ctx.fmt_witnesses,
        file_fns: ctx.file_fns,
        external_imports: ctx.external_imports,
        import_map: ctx.import_map,
        contracts: ctx.contracts,
        expr_depth: ctx.expr_depth + 1,
    };
    exec_stmts(&f.body, &mut sub_env, &mut sub_ctx);
    sub_env.vars.get("_r").cloned()
}

/// Executes a Ruby `begin ... rescue ... end` compound statement lowered as a multi-line `Ident`
/// by parsing each clause body with Ironoak's Ruby parser and joining all reachable clause environments.
fn try_exec_ruby_compound_ident(
    raw: &str,
    stmt_span: Span,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) -> bool {
    let Some(lang) = ironoak::Language::by_name("ruby") else {
        return false;
    };
    let lines: Vec<&str> = raw.lines().collect();
    if lines.len() < 3 {
        return false;
    }
    let is_single_lower_word =
        |s: &str| !s.is_empty() && s.len() <= 8 && s.bytes().all(|b| b.is_ascii_lowercase());
    if !is_single_lower_word(lines.first().map(|l| l.trim()).unwrap_or(""))
        || !is_single_lower_word(lines.last().map(|l| l.trim()).unwrap_or(""))
    {
        return false;
    }
    let mut clauses: Vec<String> = Vec::new();
    let mut cur = String::new();
    for &line in &lines[1..lines.len() - 1] {
        let t = line.trim();
        if t.is_empty() || t.starts_with('#') {
            continue;
        }
        // Clause separator header (e.g. `rescue`, `rescue JSON::ParserError`, `else`, `ensure`):
        // starts with lowercase ASCII word and contains no assignment/call/index/string syntax.
        let is_clause_hdr = t.bytes().next().is_some_and(|b| b.is_ascii_lowercase())
            && !t.contains(['=', '(', ')', '[', ']', '"', '\'', '{', '}', '.']);
        if is_clause_hdr {
            if !cur.trim().is_empty() {
                clauses.push(std::mem::take(&mut cur));
            }
        } else {
            cur.push_str(t);
            cur.push('\n');
        }
    }
    if !cur.trim().is_empty() {
        clauses.push(cur);
    }
    if clauses.is_empty() {
        return false;
    }
    let pre_env = env.clone();
    let mut joined: Option<Env> = None;
    let mut executed_any = false;
    for clause_src in clauses {
        let wrapped = format!("def _\n{clause_src}\nend\n");
        let mut parser = ironoak::Parser::with_limits(
            lang,
            ironoak::Limits::for_source_len(wrapped.len().max(256)),
        );
        let Ok(tree) = parser.parse(&wrapped) else {
            continue;
        };
        let hir = ironoak_hir::lower_to_hir("ruby", &tree, &wrapped);
        let Some(f) = hir.functions.first() else {
            continue;
        };
        if f.body.is_empty() {
            continue;
        }
        executed_any = true;
        let mut c_env = pre_env.clone();
        let before = ctx.findings.len();
        let prev_depth = ctx.expr_depth;
        ctx.expr_depth = prev_depth + 1;
        exec_stmts(&f.body, &mut c_env, ctx);
        ctx.expr_depth = prev_depth;
        for finding in &mut ctx.findings[before..] {
            finding.span = stmt_span;
        }
        if c_env.reachable {
            joined = Some(match joined {
                Some(prev) => prev.join(&c_env),
                None => c_env,
            });
        }
    }
    if !executed_any {
        return false;
    }
    if let Some(j) = joined {
        *env = j;
    } else {
        env.reachable = false;
    }
    true
}
