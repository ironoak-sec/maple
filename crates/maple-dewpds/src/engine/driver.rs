use crate::domain::{
    AbstractVal, AllocOrigin, DualAlphabet, DualInterval, Env, INF, NEG_INF, Provenance,
    StringTemplate, Typestate,
};
use crate::epistemic::RawFinding;
use crate::preproc::{MacroTable, MacroVal};
use crate::pure_lang_cwes::{check_resource_lifecycle_with_source, run_structural_layer_a_checks};
use crate::summary::{SummaryTable, WorkspaceSummary};
use ironoak_hir::{
    BinOp, HirExpr, HirFn, HirLiteral, HirStmt, HirTarget, HirVisibility, Span, UnaryOp, parse_type,
};
use maple_core::axioms::{
    is_c_alloc, is_c_const_or_static_kw, is_c_free, is_c_noreturn, is_c_volatile_kw,
    is_py_repr_or_str, is_receiver_ident, is_std_program_entry, is_string_type_name,
};
use maple_core::{AnalysisLayer, GraphFile, HeaderTable, ScanConfig, ViolationKind};
use std::collections::{BTreeMap, BTreeSet};

use super::call::unwrap_casts;
use super::cond::{eval_cond_branch_envs, eval_cond_static, refine_env_by_cond};
use super::cpp_decl::{
    bind_cpp_unresolved_non_new_ptr_decl, check_cpp_placement_new_size_overflow,
    parse_c_fn_ptr_init, seed_cpp_ref_aliases, seed_cpp_stack_placement_new_decls,
    seed_cpp_static_local_arrays, seed_cpp_typedef_decls,
};
use super::expr::{eval_expr, eval_literal, root_ident_of_expr, split_top_level_commas};
use super::stmt::{
    collect_index_written_bases, exec_stmt, exec_stmts, is_single_shot_loop_body,
    stmts_end_with_return,
};
use super::types::{is_all_caps_c_macro, normalize_hir_type};
use super::{AnalyzeContext, WS_RET_DOMAINS, WsRetDomainsGuard};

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

pub(super) fn stmts_have_any_dealloc(stmts: &[HirStmt]) -> bool {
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
