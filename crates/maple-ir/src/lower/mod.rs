//! Pure syntactic desugaring from [`ironoak_hir::HirFile`] into [`crate::ir::MirModule`].
//!
//! This module is a pure compiler frontend: it lowers all 13 [`HirStmt`] and 17
//! [`HirExpr`] variants into explicit basic-block CFGs, unified [`Place`] L-values,
//! unevaluated `sizeof` expressions, C/C++ union offset-0 aliases, C++/C#/PHP
//! references, stack array allocations, and lifted closures/local functions.
//! Zero security heuristics or framework catalogs live in this module.

mod c_decl;
mod expr;
mod lang_ops;
mod preproc;
mod stmt;
mod switch;

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_shapes;

use std::collections::{HashMap, HashSet};

use ironoak::NodeRef;
use ironoak_hir::{
    HirArg, HirClass, HirExpr, HirFile, HirFn, HirLiteral, HirParam, HirStmt, HirTarget, Span,
    UnaryOp, lower_to_hir,
};

use crate::ir::{
    BasicBlock, BlockId, FnId, GlobalId, LocalId, MirClass, MirFn, MirGlobal, MirInst, MirInstKind,
    MirLocal, MirModule, MirTerm, MirType, Operand,
};

use self::c_decl::{PendingFnPtrDecl, extract_c_fn_ptr_decls};
use self::preproc::{
    contains_single_amp, eval_const_int_expr, extract_c_defines, extract_c_unions,
    is_ident_continue, is_simple_ident, is_union_type, parse_c_literal_operand, strip_outer_parens,
};
use self::stmt::{LocalDecl, LoopTarget};

const MAX_DEFINE_DEPTH: usize = 8;

/// Lowers an [`ironoak_hir::HirFile`] and its backing `source` text into a [`MirModule`].
pub fn lower_hir_to_mir(file_id: u32, path: &str, hir: &HirFile, source: &str) -> MirModule {
    let lang = hir.language;
    let defines = if matches!(lang, "c" | "cpp") {
        extract_c_defines(source)
    } else {
        HashMap::new()
    };
    let unions = if matches!(lang, "c" | "cpp") {
        extract_c_unions(source, hir)
    } else {
        HashSet::new()
    };

    let mut ctx = ModuleCtx {
        file_id,
        lang,
        source,
        defines,
        unions,
        globals: Vec::new(),
        global_by_name: HashMap::new(),
        global_raw_tys: HashMap::new(),
        classes: Vec::new(),
        class_fields: HashMap::new(),
        class_field_types: HashMap::new(),
        class_ctors: HashMap::new(),
        known_fn_names: HashSet::new(),
        route_handler_fns: HashSet::new(),
        functions: Vec::new(),
        closure_counter: 0,
    };

    // 1. Pre-register known function names so direct calls aren't mistaken for indirect globals.
    let (rec_cpp_fns, rec_cpp_globals) = if lang == "cpp" {
        recover_cpp_file_items(source, &hir.functions)
    } else {
        (Vec::new(), Vec::new())
    };
    let mut rec_cpp_fn_map: HashMap<usize, HirFn> = HashMap::with_capacity(rec_cpp_fns.len());
    for (idx, hf) in rec_cpp_fns {
        ctx.known_fn_names.insert(hf.name.clone());
        rec_cpp_fn_map.insert(idx, hf);
    }
    for f in &hir.functions {
        if !f.name.is_empty() {
            ctx.known_fn_names.insert(f.name.clone());
        }
    }
    for cls in &hir.classes {
        if lang == "cpp" && is_cpp_namespace(source, cls) {
            for m in &cls.methods {
                ctx.known_fn_names.insert(m.name.clone());
                if !cls.name.is_empty() {
                    ctx.known_fn_names
                        .insert(format!("{}::{}", cls.name, m.name));
                }
            }
        }
    }

    // 2. Register module-level constants and top-level variable declarations as globals.
    for (name, lit) in &hir.consts {
        ctx.register_global(
            name.clone(),
            None,
            Some(lower_literal(lit)),
            true,
            false,
            (0, 0),
        );
    }

    for g in rec_cpp_globals {
        let init_const = g.init.as_ref().and_then(|e| ctx.try_eval_const_expr(e));
        ctx.register_global(
            g.name,
            g.ty.as_deref(),
            init_const,
            g.is_const,
            g.is_static,
            span_tuple(g.span),
        );
    }

    // Collect top-level statements, hoisting any C++ `namespace { ... }` free functions/globals
    // that arrived wrapped inside a top-level `HirStmt::Block`.
    let mut hoisted_ns_fns: Vec<(HirFn, Option<String>)> = Vec::new();
    let mut effective_top_stmts: Vec<HirStmt> = Vec::with_capacity(hir.top_stmts.len());
    for stmt in &hir.top_stmts {
        if lang == "cpp"
            && collect_cpp_namespace_block_items(source, stmt, &mut ctx, &mut hoisted_ns_fns)
        {
            continue;
        }
        if let HirStmt::VarDecl {
            target,
            ty,
            init,
            is_const,
            span,
        } = stmt
        {
            let slice = slice_span(source, *span);
            let names = collect_target_names(target);
            if matches!(lang, "c" | "cpp")
                && init.is_none()
                && !names.is_empty()
                && names.iter().all(|n| is_c_fn_prototype(slice, n))
            {
                for name in names {
                    ctx.known_fn_names.insert(name);
                }
                continue;
            }
            let is_static = has_word(slice, "static");
            let init_const = init.as_ref().and_then(|e| ctx.try_eval_const_expr(e));
            for name in names {
                ctx.register_global(
                    name,
                    ty.as_deref(),
                    init_const.clone(),
                    *is_const,
                    is_static,
                    span_tuple(*span),
                );
            }
        }
        effective_top_stmts.push(stmt.clone());
    }

    // 3. Collect class metadata, fields (including single-file inheritance), and constructors.
    for cls in &hir.classes {
        if lang == "cpp" && is_cpp_namespace(source, cls) {
            for f in &cls.fields {
                let s = slice_span(source, f.span);
                let init_const = f.init.as_ref().and_then(|e| ctx.try_eval_const_expr(e));
                ctx.register_global(
                    f.name.clone(),
                    f.ty.as_deref(),
                    init_const,
                    has_word(s, "const") || has_word(s, "constexpr"),
                    has_word(s, "static"),
                    span_tuple(f.span),
                );
            }
            continue;
        }
        ctx.register_class(cls);
    }
    ctx.propagate_inherited_fields();

    // 4. Lower class methods, constructors, and C++ namespace free functions.
    for cls in &hir.classes {
        let is_ns = lang == "cpp" && is_cpp_namespace(source, cls);
        let is_rb_ctrl = lang == "ruby"
            && ctx.classes.iter().any(|c| {
                c.name == cls.name
                    && c.span == span_tuple(cls.span)
                    && is_ruby_controller_bases(&c.bases)
            });
        for method in &cls.methods {
            if method.body.is_empty() && !slice_span(source, method.span).contains('{') {
                continue;
            }
            if is_ns {
                let qn = if cls.name.is_empty() {
                    method.name.clone()
                } else {
                    format!("{}::{}", cls.name, method.name)
                };
                ctx.lower_free_function_with_qname(method, qn);
            } else if is_rb_ctrl
                && !method.is_constructor
                && method.name != "initialize"
                && is_ruby_method_public(source, cls.span, method.span)
            {
                let mut ann = method.clone();
                if !ann.annotations.iter().any(|a| a == "@controller") {
                    ann.annotations.push("@controller".into());
                }
                ctx.lower_function(&ann, Some(&cls.name));
            } else {
                ctx.lower_function(method, Some(&cls.name));
            }
        }
    }

    // 4b. Lower C++ namespace functions hoisted from top-level `HirStmt::Block`s.
    for (func, ns_name) in &hoisted_ns_fns {
        if func.body.is_empty() && !slice_span(source, func.span).contains('{') {
            continue;
        }
        let qn = match ns_name.as_deref() {
            Some(ns) if !ns.is_empty() => format!("{ns}::{}", func.name),
            _ => func.name.clone(),
        };
        ctx.lower_free_function_with_qname(func, qn);
    }

    // 5. Lower top-level functions (skipping bodyless extern prototypes).
    for (idx, orig_func) in hir.functions.iter().enumerate() {
        let func = rec_cpp_fn_map.get(&idx).unwrap_or(orig_func);
        if !func.body.is_empty() || slice_span(source, func.span).contains('{') {
            ctx.lower_function(func, None);
        }
    }

    // 6. Emit `<module>` entry function when executable top-level statements exist.
    if should_emit_module_fn(lang, &effective_top_stmts, &ctx) {
        let mod_fn = HirFn {
            name: "<module>".into(),
            class_name: None,
            params: Vec::new(),
            return_ty: None,
            annotations: Vec::new(),
            is_method: false,
            is_constructor: false,
            is_async: false,
            is_test: false,
            body: effective_top_stmts,
            span: Span::new(0, source.len() as u32),
        };
        ctx.lower_function(&mod_fn, None);
    }

    if !ctx.route_handler_fns.is_empty() {
        for f in &mut ctx.functions {
            if (ctx.route_handler_fns.contains(&f.name)
                || ctx.route_handler_fns.contains(&f.qualified_name))
                && !f.annotations.iter().any(|a| a == "@route")
            {
                f.annotations.push("@route".into());
            }
        }
    }

    MirModule {
        file_id,
        path: path.to_string(),
        language: lang,
        imports: hir.imports.clone(),
        globals: ctx.globals,
        unions: ctx.unions,
        classes: ctx.classes,
        functions: ctx.functions,
        defines: ctx.defines,
    }
}

fn is_cpp_namespace(source: &str, cls: &HirClass) -> bool {
    let slice = slice_span(source, cls.span).trim_start();
    let s = slice
        .strip_prefix("inline")
        .filter(|r| r.starts_with(char::is_whitespace))
        .map_or(slice, str::trim_start);
    lang_ops::starts_with_kw(s, "namespace")
}

fn extract_preceding_namespace_name(source: &str, block_start: u32) -> Option<String> {
    let prefix = source
        .get(..(block_start as usize).min(source.len()))?
        .trim_end();
    let after_kw = &prefix[prefix.rfind("namespace")? + "namespace".len()..];
    if after_kw
        .as_bytes()
        .first()
        .is_some_and(|&b| is_ident_continue(b))
        || after_kw.contains([';', '}'])
    {
        return None;
    }
    let name = after_kw.trim();
    (name.is_empty() || name.bytes().all(|b| is_ident_continue(b) || b == b':'))
        .then(|| name.to_string())
}

fn collect_cpp_namespace_block_items(
    source: &str,
    stmt: &HirStmt,
    ctx: &mut ModuleCtx<'_>,
    out_fns: &mut Vec<(HirFn, Option<String>)>,
) -> bool {
    let HirStmt::Block { stmts, span } = stmt else {
        return false;
    };
    let ns_name = extract_preceding_namespace_name(source, span.start);
    if ns_name.is_none() && !stmts.iter().any(|s| matches!(s, HirStmt::LocalFn(_))) {
        return false;
    }
    for s in stmts {
        match s {
            HirStmt::LocalFn(hf) => {
                ctx.known_fn_names.insert(hf.name.clone());
                if let Some(ns) = ns_name.as_deref().filter(|n| !n.is_empty()) {
                    ctx.known_fn_names.insert(format!("{ns}::{}", hf.name));
                }
                out_fns.push((hf.clone(), ns_name.clone()));
            }
            HirStmt::VarDecl {
                target,
                ty,
                init,
                is_const,
                span: vspan,
            } => {
                let is_static = has_word(slice_span(source, *vspan), "static");
                let init_const = init.as_ref().and_then(|e| ctx.try_eval_const_expr(e));
                for name in collect_target_names(target) {
                    ctx.register_global(
                        name,
                        ty.as_deref(),
                        init_const.clone(),
                        *is_const,
                        is_static,
                        span_tuple(*vspan),
                    );
                }
            }
            HirStmt::Block { .. } => {
                let _ = collect_cpp_namespace_block_items(source, s, ctx, out_fns);
            }
            _ => {}
        }
    }
    true
}

fn should_emit_module_fn(lang: &str, top_stmts: &[HirStmt], ctx: &ModuleCtx<'_>) -> bool {
    !top_stmts.is_empty()
        && (matches!(
            lang,
            "php" | "php_only" | "python" | "javascript" | "typescript" | "ruby" | "bash"
        ) || top_stmts.iter().any(|s| match s {
            HirStmt::VarDecl { init: Some(e), .. } => ctx.try_eval_const_expr(e).is_none(),
            HirStmt::VarDecl { init: None, .. } => false,
            _ => true,
        }))
}

struct ModuleCtx<'a> {
    file_id: u32,
    lang: &'static str,
    source: &'a str,
    defines: HashMap<String, String>,
    unions: HashSet<String>,
    globals: Vec<MirGlobal>,
    global_by_name: HashMap<String, GlobalId>,
    global_raw_tys: HashMap<GlobalId, String>,
    classes: Vec<MirClass>,
    class_fields: HashMap<String, HashSet<String>>,
    class_field_types: HashMap<String, HashMap<String, MirType>>,
    class_ctors: HashMap<String, String>,
    known_fn_names: HashSet<String>,
    route_handler_fns: HashSet<String>,
    functions: Vec<MirFn>,
    closure_counter: u32,
}

fn is_c_global_array(raw_ty: &str, decl_slice: &str, name: &str) -> bool {
    if raw_ty.contains("(*") || name.is_empty() {
        return false;
    }
    if raw_ty.contains('[') && raw_ty.contains(']') {
        return true;
    }
    let lhs = decl_slice.split('=').next().unwrap_or(decl_slice);
    lhs.find(name).is_some_and(|pos| {
        lhs[pos + name.len()..].trim_start().starts_with('[')
            && lhs[pos + name.len()..].contains(']')
    })
}

impl<'a> ModuleCtx<'a> {
    fn register_global(
        &mut self,
        name: String,
        raw_ty: Option<&str>,
        init_const: Option<Operand>,
        is_const: bool,
        is_static: bool,
        span: (u32, u32),
    ) -> GlobalId {
        if let Some(&existing) = self.global_by_name.get(&name) {
            if let Some(val) = init_const
                && self.globals[existing.index()].init_const.is_none()
            {
                self.globals[existing.index()].init_const = Some(val);
            }
            return existing;
        }
        let id = GlobalId(self.globals.len() as u32);
        let ty_str = raw_ty.unwrap_or("");
        let ty = parse_mir_type(self.lang, ty_str);
        let is_union = is_union_type(&self.unions, ty_str);
        let decl_slice = if span.0 < span.1 && (span.1 as usize) <= self.source.len() {
            &self.source[span.0 as usize..span.1 as usize]
        } else {
            ""
        };
        let is_static_array =
            matches!(self.lang, "c" | "cpp") && is_c_global_array(ty_str, decl_slice, &name);
        if !ty_str.is_empty() {
            self.global_raw_tys.insert(id, ty_str.to_string());
        }
        self.global_by_name.insert(name.clone(), id);
        self.globals.push(MirGlobal {
            id,
            name,
            ty,
            init_const,
            is_const,
            is_static,
            is_static_array,
            is_union,
            span,
        });
        id
    }

    fn register_class(&mut self, cls: &HirClass) {
        let mut fields = Vec::with_capacity(cls.fields.len());
        let mut field_names = HashSet::with_capacity(cls.fields.len());
        let mut field_types = HashMap::with_capacity(cls.fields.len());
        for f in &cls.fields {
            let ty =
                f.ty.as_deref()
                    .map_or(MirType::Unknown, |t| parse_mir_type(self.lang, t));
            let init = f.init.as_ref().and_then(|e| self.try_eval_const_expr(e));
            field_names.insert(f.name.clone());
            if ty != MirType::Unknown {
                field_types.insert(f.name.clone(), ty.clone());
            }
            fields.push((f.name.clone(), ty, init));
        }
        let mut ctor_name = None;
        let methods: Vec<String> = cls
            .methods
            .iter()
            .map(|m| {
                let qn = format!("{}::{}", cls.name, m.name);
                if ctor_name.is_none() && is_ctor_method(cls, m) {
                    ctor_name = Some(qn.clone());
                }
                qn
            })
            .collect();
        if let Some(ref ctor) = ctor_name {
            self.class_ctors.insert(cls.name.clone(), ctor.clone());
        }
        self.class_fields.insert(cls.name.clone(), field_names);
        self.class_field_types.insert(cls.name.clone(), field_types);
        let mut bases = cls.bases.clone();
        if self.lang == "ruby"
            && let Some(full) = extract_ruby_superclass(self.source, cls.span)
            && !bases.iter().any(|b| b == &full)
        {
            if bases.len() == 1 && full.starts_with(&bases[0]) {
                bases[0] = full;
            } else {
                bases.push(full);
            }
        }
        self.classes.push(MirClass {
            name: cls.name.clone(),
            bases,
            fields,
            ctor_name,
            methods,
            span: span_tuple(cls.span),
        });
    }

    fn propagate_inherited_fields(&mut self) {
        let base_map: Vec<(String, Vec<String>)> = self
            .classes
            .iter()
            .map(|c| (c.name.clone(), c.bases.clone()))
            .collect();
        for _ in 0..4 {
            let mut changed = false;
            for (name, bases) in &base_map {
                let (mut inherited, mut inherited_tys) = (Vec::new(), Vec::new());
                for b in bases {
                    let sb = b.rsplit(&[':', '.'][..]).next().unwrap_or(b);
                    if let Some(bf) = self.class_fields.get(sb) {
                        inherited.extend(bf.iter().cloned());
                    }
                    if let Some(bt) = self.class_field_types.get(sb) {
                        inherited_tys.extend(bt.iter().map(|(k, v)| (k.clone(), v.clone())));
                    }
                }
                if let Some(entry) = self.class_fields.get_mut(name) {
                    for f in inherited {
                        changed |= entry.insert(f);
                    }
                }
                if let Some(ty_entry) = self.class_field_types.get_mut(name) {
                    for (k, v) in inherited_tys {
                        ty_entry.entry(k).or_insert(v);
                    }
                }
            }
            if !changed {
                break;
            }
        }
    }

    fn try_eval_const_expr(&self, expr: &HirExpr) -> Option<Operand> {
        match expr {
            HirExpr::Lit { value, .. } => Some(lower_literal(value)),
            HirExpr::Unary {
                op: UnaryOp::Neg,
                operand,
                ..
            } => match self.try_eval_const_expr(operand)? {
                Operand::ConstInt(v, ty) => Some(Operand::ConstInt(v.wrapping_neg(), ty)),
                Operand::ConstFloat(v, ty) => Some(Operand::ConstFloat(-v, ty)),
                _ => None,
            },
            HirExpr::Unary {
                op: UnaryOp::Plus,
                operand,
                ..
            } => self.try_eval_const_expr(operand),
            HirExpr::Ident { name, .. } => self.eval_define_const_only(name, 0),
            _ => None,
        }
    }

    fn eval_define_const_only(&self, name: &str, depth: usize) -> Option<Operand> {
        if depth >= MAX_DEFINE_DEPTH {
            return None;
        }
        let val = strip_outer_parens(self.defines.get(name)?.trim());
        parse_c_literal_operand(val)
            .or_else(|| {
                is_simple_ident(val)
                    .then(|| self.eval_define_const_only(val, depth + 1))
                    .flatten()
            })
            .or_else(|| {
                eval_const_int_expr(val, &self.defines, depth + 1).map(|v| {
                    Operand::ConstInt(
                        v,
                        MirType::Int {
                            bits: 64,
                            signed: true,
                        },
                    )
                })
            })
    }

    fn lower_function(&mut self, hf: &HirFn, enclosing_class: Option<&str>) -> FnId {
        let cls = enclosing_class
            .map(str::to_string)
            .or_else(|| hf.class_name.clone());
        let qn = cls
            .as_deref()
            .map_or_else(|| hf.name.clone(), |c| format!("{c}::{}", hf.name));
        self.lower_function_inner(hf, cls, qn, false)
    }

    fn lower_function_with_qname(&mut self, hf: &HirFn, cls: Option<String>, qn: String) -> FnId {
        self.lower_function_inner(hf, cls, qn, false)
    }

    fn lower_free_function_with_qname(&mut self, hf: &HirFn, qn: String) -> FnId {
        self.lower_function_inner(hf, None, qn, true)
    }

    fn lower_function_inner(
        &mut self,
        hf: &HirFn,
        class_name: Option<String>,
        qualified_name: String,
        force_free_fn: bool,
    ) -> FnId {
        let fn_id = FnId(self.functions.len() as u32);
        let is_ctor = !force_free_fn
            && (hf.is_constructor
                || class_name.as_deref().is_some_and(|c| {
                    c == hf.name
                        || matches!(hf.name.as_str(), "__init__" | "__construct" | "constructor")
                }));
        let is_method = !force_free_fn && (hf.is_method || class_name.is_some());
        let return_ty = hf
            .return_ty
            .as_deref()
            .map_or(MirType::Unknown, |t| parse_mir_type(self.lang, t));
        let mut annotations = hf.annotations.clone();
        if !is_method && matches!(self.lang, "c" | "cpp") {
            let sig_head = slice_span(self.source, hf.span)
                .split('(')
                .next()
                .unwrap_or("");
            if has_word(sig_head, "static") {
                annotations.push("@internal_linkage".to_string());
            }
        }
        self.functions.push(MirFn {
            id: fn_id,
            file_id: self.file_id,
            name: hf.name.clone(),
            class_name: class_name.clone(),
            qualified_name: qualified_name.clone(),
            params: Vec::new(),
            return_ty,
            annotations,
            is_method,
            is_constructor: is_ctor,
            is_async: hf.is_async,
            is_test: has_test_annotation(&hf.annotations),
            locals: Vec::new(),
            blocks: Vec::new(),
            span: span_tuple(hf.span),
        });
        let mut fb = FnBuilder::new(
            self,
            qualified_name,
            class_name,
            is_method,
            is_ctor,
            hf.name == "<module>",
            span_tuple(hf.span),
        );
        fb.bind_params(&hf.params);
        if fb.mctx.lang == "ruby"
            && hf
                .annotations
                .iter()
                .any(|a| a == "@controller" || a == "@route")
        {
            fb.bind_ruby_controller_implicits(&hf.body);
        }
        fb.lower_stmts(&hf.body);
        fb.flush_outer_c_fn_ptr_decls();
        let (params, locals, blocks) = fb.finish();
        let slot = &mut self.functions[fn_id.index()];
        (slot.params, slot.locals, slot.blocks) = (params, locals, blocks);
        fn_id
    }
}

struct FnBuilder<'m, 'a> {
    mctx: &'m mut ModuleCtx<'a>,
    qualified_name: String,
    class_name: Option<String>,
    is_method: bool,
    is_constructor: bool,
    is_module_fn: bool,
    fn_span: (u32, u32),
    params: Vec<LocalId>,
    locals: Vec<MirLocal>,
    local_raw_tys: HashMap<LocalId, String>,
    /// Scoped symbol table stack: inner scopes shadow outer scopes cleanly.
    scopes: Vec<HashMap<String, LocalId>>,
    /// Locals known to hold a function pointer or closure value.
    callable_locals: HashSet<LocalId>,
    /// Recovered C inline function-pointer declarations interleaved by source span.
    pending_c_fn_ptr_decls: Vec<PendingFnPtrDecl>,
    this_local: Option<LocalId>,
    blocks: Vec<BasicBlock>,
    cur_bb: BlockId,
    terminated: bool,
    loop_stack: Vec<LoopTarget>,
    catch_stack: Vec<BlockId>,
    temp_counter: u32,
}

impl<'m, 'a> FnBuilder<'m, 'a> {
    fn new(
        mctx: &'m mut ModuleCtx<'a>,
        qualified_name: String,
        class_name: Option<String>,
        is_method: bool,
        is_constructor: bool,
        is_module_fn: bool,
        fn_span: (u32, u32),
    ) -> Self {
        let pending_c_fn_ptr_decls = if mctx.lang == "c" && !is_module_fn {
            extract_c_fn_ptr_decls(mctx.source, fn_span)
        } else {
            Vec::new()
        };
        let entry = BasicBlock {
            id: BlockId(0),
            insts: Vec::new(),
            term: MirTerm::Unreachable,
        };
        Self {
            mctx,
            qualified_name,
            class_name,
            is_method,
            is_constructor,
            is_module_fn,
            fn_span,
            params: Vec::new(),
            locals: Vec::new(),
            local_raw_tys: HashMap::new(),
            scopes: vec![HashMap::new()],
            callable_locals: HashSet::new(),
            pending_c_fn_ptr_decls,
            this_local: None,
            blocks: vec![entry],
            cur_bb: BlockId(0),
            terminated: false,
            loop_stack: Vec::new(),
            catch_stack: Vec::new(),
            temp_counter: 0,
        }
    }

    fn bind_params(&mut self, hir_params: &[HirParam]) {
        // Register implicit receiver `this` at LocalId(0) on methods and constructors
        // unless parameter 0 is already an explicit `self` / `this` / `$this`.
        if self.is_method || self.is_constructor {
            let explicit_self = hir_params
                .first()
                .is_some_and(|p| matches!(p.name.trim_start_matches('$'), "self" | "this" | "cls"));
            if !explicit_self {
                let mut decl = LocalDecl::simple("this".into(), MirType::Aggregate, self.fn_span);
                (decl.type_name, decl.is_param, decl.is_const) =
                    (self.class_name.clone(), true, true);
                let this_id = self.alloc_local(decl);
                self.params.push(this_id);
                for alias in ["this", "self", "$this"] {
                    self.bind_name(alias, this_id);
                }
                self.this_local = Some(this_id);
            }
        }

        // Recover leading named parameters of C/C++ variadic functions (`void f(char *data, ...)`)
        // when upstream HIR omits the parameter list due to `...`.
        let recovered_variadic: Vec<HirParam> =
            if matches!(self.mctx.lang, "c" | "cpp") && hir_params.is_empty() {
                lang_ops::recover_c_variadic_params(self.mctx.source, self.fn_span)
            } else {
                Vec::new()
            };
        let eff_params: &[HirParam] = if recovered_variadic.is_empty() {
            hir_params
        } else {
            &recovered_variadic
        };

        for (idx, p) in eff_params.iter().enumerate() {
            if matches!(self.mctx.lang, "c" | "cpp") && p.name.trim() == "void" && p.ty.is_none() {
                continue;
            }
            let p_slice = slice_span(self.mctx.source, p.span);
            let clean_name = clean_param_name(&p.name);
            let raw_ty_owned: String;
            let raw_ty = match p.ty.as_deref() {
                Some(t) if self.mctx.lang == "java" && !t.contains('[') => {
                    match lang_ops::java_trailing_array_brackets(p_slice, &clean_name) {
                        Some(br) => {
                            raw_ty_owned = format!("{}{br}", t.trim());
                            raw_ty_owned.as_str()
                        }
                        None => t,
                    }
                }
                Some(t) => t,
                None => "",
            };
            let is_ref = is_ref_param(self.mctx.lang, raw_ty, &p.name, p_slice);
            let is_fn_ptr =
                raw_ty.contains("(*") || p.name.contains("(*") || p_slice.contains("(*");
            let mut ty = parse_mir_type(self.mctx.lang, raw_ty);
            if matches!(self.mctx.lang, "c" | "cpp")
                && !is_fn_ptr
                && !raw_ty.contains(['*', '['])
                && (p.name.contains('*') || p_slice.contains('*'))
            {
                let elem_bits = ty
                    .byte_width()
                    .filter(|&b| b > 0)
                    .and_then(|b| u8::try_from(b * 8).ok());
                ty = MirType::Ptr { elem_bits };
            } else if ty == MirType::Unknown && is_fn_ptr {
                ty = MirType::Ptr { elem_bits: None };
            }
            let is_union = is_union_type(&self.mctx.unions, raw_ty);
            let trimmed = raw_ty.trim();
            let type_name = if trimmed.is_empty() {
                None
            } else if matches!(self.mctx.lang, "c" | "cpp")
                && matches!(ty, MirType::Ptr { .. })
                && !trimmed.contains('*')
            {
                Some(format!("{trimmed} *"))
            } else {
                Some(trimmed.to_string())
            };
            let mut decl = LocalDecl::simple(clean_name.clone(), ty, span_tuple(p.span));
            (
                decl.type_name,
                decl.is_param,
                decl.is_ref_param,
                decl.is_union,
            ) = (type_name, true, is_ref, is_union);
            let id = self.alloc_local(decl);
            if !raw_ty.is_empty() {
                self.local_raw_tys.insert(id, raw_ty.to_string());
            }
            if is_fn_ptr {
                self.callable_locals.insert(id);
            }
            self.params.push(id);
            self.bind_name(&clean_name, id);
            if idx == 0
                && (self.is_method || self.is_constructor)
                && self.this_local.is_none()
                && matches!(clean_name.as_str(), "self" | "this" | "cls")
            {
                self.this_local = Some(id);
                for alias in ["this", "self", "$this"] {
                    self.bind_name(alias, id);
                }
            }
        }
    }

    fn bind_ruby_controller_implicits(&mut self, body: &[HirStmt]) {
        let mut referenced = Vec::new();
        stmt::collect_stmt_idents(body, &mut referenced);
        for (name, ty_name) in [
            ("params", "Request"),
            ("cookies", "Request"),
            ("request", "Request"),
            ("response", "Response"),
        ] {
            if referenced.iter().any(|r| r == name) && self.lookup_local(name).is_none() {
                let mut decl = LocalDecl::simple(name.into(), MirType::Aggregate, self.fn_span);
                (decl.type_name, decl.is_param, decl.is_const) = (Some(ty_name.into()), true, true);
                let id = self.alloc_local(decl);
                self.bind_name(name, id);
            }
        }
    }

    fn alloc_local(&mut self, s: LocalDecl) -> LocalId {
        let id = LocalId(self.locals.len() as u32);
        self.locals.push(MirLocal {
            id,
            name: s.name,
            ty: s.ty,
            type_name: s.type_name,
            is_param: s.is_param,
            is_ref_param: s.is_ref_param,
            is_const: s.is_const,
            is_union: s.is_union,
            stack_array_len: s.stack_array_len,
            span: s.span,
        });
        id
    }

    fn alloc_temp(&mut self, ty: MirType, span: (u32, u32)) -> LocalId {
        let idx = self.temp_counter;
        self.temp_counter += 1;
        self.alloc_local(LocalDecl::simple(format!("_t{idx}"), ty, span))
    }

    fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
    }
    fn pop_scope(&mut self) {
        if self.scopes.len() > 1 {
            self.scopes.pop();
        }
    }
    fn bind_name(&mut self, name: &str, id: LocalId) {
        if let Some(s) = self.scopes.last_mut() {
            s.insert(name.into(), id);
        }
    }
    fn lookup_local(&self, name: &str) -> Option<LocalId> {
        self.scopes.iter().rev().find_map(|s| s.get(name).copied())
    }
    fn new_block(&mut self) -> BlockId {
        let id = BlockId(self.blocks.len() as u32);
        self.blocks.push(BasicBlock {
            id,
            insts: Vec::new(),
            term: MirTerm::Unreachable,
        });
        id
    }
    fn switch_to(&mut self, bb: BlockId) {
        (self.cur_bb, self.terminated) = (bb, false);
    }
    fn emit(&mut self, kind: MirInstKind, span: (u32, u32)) {
        if !self.terminated {
            self.blocks[self.cur_bb.index()]
                .insts
                .push(MirInst { kind, span });
        }
    }
    fn terminate(&mut self, term: MirTerm) {
        if !self.terminated {
            (self.blocks[self.cur_bb.index()].term, self.terminated) = (term, true);
        }
    }
    fn finish(mut self) -> (Vec<LocalId>, Vec<MirLocal>, Vec<BasicBlock>) {
        if !self.terminated {
            self.terminate(MirTerm::Return(None, (self.fn_span.1, self.fn_span.1)));
        }
        (self.params, self.locals, self.blocks)
    }
}

// =============================================================================
// Shared Pure Syntactic Utility Helpers
// =============================================================================

fn parse_mir_type(lang: &str, raw_ty: &str) -> MirType {
    let trimmed = raw_ty.trim();
    if trimmed.is_empty() {
        return MirType::Unknown;
    }
    let trimmed = match lang {
        "csharp" => trimmed.strip_prefix("System.").unwrap_or(trimmed),
        "java" => trimmed.strip_prefix("java.lang.").unwrap_or(trimmed),
        _ => trimmed,
    };
    const QUALS: &[&str] = &[
        "public",
        "private",
        "protected",
        "static",
        "readonly",
        "const",
        "ref",
        "out",
        "in",
        "final",
        "volatile",
        "transient",
        "val",
        "var",
    ];
    if !trimmed.contains(['[', '*']) {
        let base = trimmed
            .trim_end_matches('?')
            .split_whitespace()
            .rfind(|t| !QUALS.contains(t))
            .unwrap_or("");
        if (lang == "csharp" && base == "Char") || (lang == "java" && base == "Character") {
            return MirType::Int {
                bits: 16,
                signed: false,
            };
        }
        if matches!(lang, "java" | "kotlin") && matches!(base, "byte" | "Byte") {
            return MirType::Int {
                bits: 8,
                signed: true,
            };
        }
    }
    MirType::from_type_str(lang, trimmed)
}

fn has_test_annotation(annotations: &[String]) -> bool {
    const LEAVES: &[&str] = &[
        "test",
        "fact",
        "theory",
        "testmethod",
        "parameterizedtest",
        "repeatedtest",
        "unittest",
    ];
    annotations.iter().any(|ann| {
        let low = ann
            .trim()
            .trim_start_matches(['@', '[', '#'])
            .trim_start_matches('[')
            .trim_end_matches(']')
            .split('(')
            .next()
            .unwrap_or("")
            .trim()
            .to_ascii_lowercase();
        low.contains("pytest") || LEAVES.contains(&low.rsplit(['.', ':', ' ']).next().unwrap_or(""))
    })
}

#[inline]
fn span_tuple(s: Span) -> (u32, u32) {
    (s.start, s.end)
}

fn slice_span(source: &str, span: Span) -> &str {
    source
        .get(span.start as usize..(span.end as usize).min(source.len()))
        .unwrap_or("")
}

fn lower_literal(lit: &HirLiteral) -> Operand {
    match lit {
        HirLiteral::Int(v) => Operand::ConstInt(
            *v as i128,
            MirType::Int {
                bits: 64,
                signed: true,
            },
        ),
        HirLiteral::Float(v) => Operand::ConstFloat(*v, MirType::Float { bits: 64 }),
        HirLiteral::Bool(b) => Operand::ConstBool(*b),
        HirLiteral::Null => Operand::ConstNull,
        HirLiteral::Str(s) => Operand::ConstStr(s.clone()),
        HirLiteral::Regex { pattern, flags } => Operand::ConstRegex {
            pattern: pattern.clone(),
            flags: flags.clone(),
        },
    }
}

fn is_ctor_method(cls: &HirClass, m: &HirFn) -> bool {
    m.is_constructor
        || m.name == cls.name
        || matches!(m.name.as_str(), "__init__" | "__construct" | "constructor")
}

fn collect_target_names(target: &HirTarget) -> Vec<String> {
    let mut out = Vec::new();
    match target {
        HirTarget::Ident(name) => out.push(clean_var_name(name)),
        HirTarget::Destructure(items) => items
            .iter()
            .for_each(|i| out.extend(collect_target_names(i))),
        HirTarget::Field { .. } | HirTarget::Index { .. } | HirTarget::Wildcard => {}
    }
    out
}

fn clean_decl_name(raw: &str, strip_dollar: bool) -> String {
    let s = raw.trim();
    if let Some(lp) = s.find("(*") {
        let rest = s[lp + 2..].trim_start();
        let nlen = rest.bytes().take_while(|&b| is_ident_continue(b)).count();
        if nlen > 0 {
            return rest[..nlen].to_string();
        }
    }
    let trim = if strip_dollar {
        &['&', '*', '$'][..]
    } else {
        &['&', '*'][..]
    };
    s.trim_start_matches(trim).trim().to_string()
}

fn clean_param_name(raw: &str) -> String {
    clean_decl_name(raw, true)
}

fn clean_var_name(raw: &str) -> String {
    clean_decl_name(raw, false)
}

fn is_ref_param(lang: &str, raw_ty: &str, raw_name: &str, slice: &str) -> bool {
    match lang {
        "cpp" => contains_single_amp(raw_ty) || contains_single_amp(slice),
        "csharp" => ["ref", "out"]
            .iter()
            .any(|w| has_word(raw_ty, w) || has_word(slice, w)),
        "php" | "php_only" => {
            raw_name.trim_start().starts_with('&')
                || contains_single_amp(raw_ty)
                || slice.contains("&$")
        }
        _ => false,
    }
}

fn is_ref_local(lang: &str, raw_ty: &str, decl_slice: &str) -> bool {
    lang == "cpp"
        && (contains_single_amp(raw_ty)
            || contains_single_amp(decl_slice.split('=').next().unwrap_or(decl_slice)))
}

fn has_word(s: &str, word: &str) -> bool {
    s.split(|c: char| !c.is_alphanumeric() && c != '_')
        .any(|t| t == word)
}

fn extract_ruby_superclass(source: &str, cls_span: Span) -> Option<String> {
    let slice = slice_span(source, cls_span);
    let header = slice.lines().next()?.split(';').next()?;
    let (_, rhs) = header.split_once('<')?;
    let base = rhs.split('#').next()?.trim();
    if base.is_empty() {
        return None;
    }
    base.bytes()
        .all(|b| is_ident_continue(b) || b == b':')
        .then(|| base.to_string())
}

fn is_ruby_controller_bases(bases: &[String]) -> bool {
    bases.iter().any(|b| {
        b.ends_with("Controller")
            || b.starts_with("ActionController::")
            || b.eq_ignore_ascii_case("actioncontroller")
    })
}

fn is_ruby_method_public(source: &str, cls_span: Span, method_span: Span) -> bool {
    let (start, mstart) = (
        cls_span.start as usize,
        (method_span.start as usize).min(source.len()),
    );
    let Some(prefix) = (start < mstart)
        .then(|| source.get(start..mstart))
        .flatten()
    else {
        return true;
    };
    if matches!(
        prefix.rsplit('\n').next().unwrap_or("").trim(),
        "private" | "protected"
    ) {
        return false;
    }
    let (mut depth, mut is_public) = (0i32, true);
    for raw_line in prefix.lines().skip(1) {
        let line = raw_line.split('#').next().unwrap_or("").trim();
        let kw = line
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .next()
            .unwrap_or("");
        if depth == 0 && line == kw {
            match kw {
                "private" | "protected" => is_public = false,
                "public" => is_public = true,
                _ => {}
            }
        }
        if matches!(
            kw,
            "def"
                | "class"
                | "module"
                | "if"
                | "unless"
                | "case"
                | "while"
                | "until"
                | "for"
                | "begin"
        ) {
            depth += 1;
        } else if kw == "end" {
            depth = (depth - 1).max(0);
        }
    }
    is_public
}

struct RecoveredCppGlobal {
    name: String,
    ty: Option<String>,
    init: Option<HirExpr>,
    is_const: bool,
    is_static: bool,
    span: Span,
}

fn recover_cpp_file_items(
    source: &str,
    hir_fns: &[HirFn],
) -> (Vec<(usize, HirFn)>, Vec<RecoveredCppGlobal>) {
    let mut rec_fns = Vec::new();
    for (idx, hf) in hir_fns.iter().enumerate() {
        if !hf.name.is_empty() || !hf.body.is_empty() {
            continue;
        }
        let Some((off, stripped)) = strip_cpp_leading_specifiers(slice_span(source, hf.span))
        else {
            continue;
        };
        let (os, oe) = (
            hf.span.start as usize + off,
            (hf.span.end as usize).min(source.len()),
        );
        if let Some(mut rec) = switch::with_cached_parser("cpp", |p| {
            lower_to_hir("cpp", &p.parse(stripped).ok()?, stripped)
                .functions
                .into_iter()
                .find(|f| !f.name.is_empty())
        })
        .flatten()
        {
            lang_ops::SpanRebase(0, os, oe).func(&mut rec);
            rec_fns.push((idx, rec));
        }
    }
    let mut rec_globals = Vec::new();
    if source.contains("static") || source.contains("const") || source.contains("namespace") {
        let ranges = switch::with_cached_parser("cpp", |p| {
            let mut out = Vec::new();
            collect_cpp_qualified_decl_ranges(p.parse(source).ok()?.root(), &mut out);
            Some(out)
        })
        .flatten()
        .unwrap_or_default();
        for (os, oe, is, ie, is_static, qual_const) in ranges {
            let Some(inner) = source.get(is..ie).filter(|s| !s.trim().is_empty()) else {
                continue;
            };
            let lhs = source
                .get(os..oe)
                .unwrap_or("")
                .split('=')
                .next()
                .unwrap_or("");
            let is_const = qual_const || has_word(lhs, "const") || has_word(lhs, "constexpr");
            let stmts = switch::with_cached_parser("cpp", |p| {
                Some(lower_to_hir("cpp", &p.parse(inner).ok()?, inner).top_stmts)
            })
            .flatten()
            .unwrap_or_default();
            for st in stmts {
                let HirStmt::VarDecl {
                    target,
                    ty,
                    mut init,
                    ..
                } = st
                else {
                    continue;
                };
                init.iter_mut()
                    .for_each(|e| lang_ops::SpanRebase(0, is, ie).expr(e));
                for name in collect_target_names(&target) {
                    if init.is_none() && is_c_fn_prototype(inner.trim(), &name) {
                        continue;
                    }
                    rec_globals.push(RecoveredCppGlobal {
                        name,
                        ty: ty.clone(),
                        init: init.clone(),
                        is_const,
                        is_static,
                        span: Span::new(os as u32, oe as u32),
                    });
                }
            }
        }
    }
    (rec_fns, rec_globals)
}

fn collect_cpp_qualified_decl_ranges(
    node: NodeRef<'_, '_>,
    out: &mut Vec<(usize, usize, usize, usize, bool, bool)>,
) {
    match node.kind() {
        "translation_unit"
        | "declaration_list"
        | "declaration_or_definition"
        | "namespace_definition" => {
            node.children()
                .for_each(|ch| collect_cpp_qualified_decl_ranges(ch, out));
        }
        "declaration" => {
            let outer = node.byte_range();
            let (mut cur, mut is_static, mut is_const, mut unwrapped) = (node, false, false, false);
            loop {
                let (mut inner_decl, mut saw_qual) = (None, false);
                for ch in cur.children() {
                    match ch.kind() {
                        "keyword_static" => (is_static, saw_qual) = (true, true),
                        "keyword_const" | "keyword_constexpr" => {
                            (is_const, saw_qual) = (true, true)
                        }
                        "keyword_inline"
                        | "keyword_extern"
                        | "keyword_mutable"
                        | "keyword_thread_local"
                        | "keyword_volatile" => saw_qual = true,
                        "declaration" => inner_decl = Some(ch),
                        _ => {}
                    }
                }
                if saw_qual && let Some(next) = inner_decl {
                    (unwrapped, cur) = (true, next);
                } else {
                    break;
                }
            }
            if unwrapped {
                let r = cur.byte_range();
                out.push((outer.start, outer.end, r.start, r.end, is_static, is_const));
            }
        }
        _ => {}
    }
}

fn strip_cpp_leading_specifiers(slice: &str) -> Option<(usize, &str)> {
    const SPECS: &[&str] = &[
        "static",
        "inline",
        "constexpr",
        "consteval",
        "constinit",
        "virtual",
        "friend",
        "explicit",
    ];
    let (mut off, mut any) = (0usize, false);
    loop {
        off += slice[off..].len() - slice[off..].trim_start().len();
        let rest = &slice[off..];
        if lang_ops::starts_with_kw(rest, "extern") {
            let a = rest["extern".len()..].trim_start();
            off = a
                .strip_prefix("\"C\"")
                .or_else(|| a.strip_prefix("\"C++\""))
                .map_or(off + "extern".len(), |r| slice.len() - r.len());
            any = true;
        } else if let Some(kw) = SPECS.iter().find(|k| lang_ops::starts_with_kw(rest, k)) {
            (off, any) = (off + kw.len(), true);
        } else {
            break;
        }
    }
    any.then(|| (off, &slice[off..]))
}

fn is_c_fn_prototype(decl_slice: &str, name: &str) -> bool {
    !name.is_empty()
        && !decl_slice.contains('=')
        && !decl_slice.contains("(*")
        && lang_ops::find_whole_word(decl_slice, name).is_some_and(|pos| {
            let after = decl_slice[pos + name.len()..].trim_start();
            after.starts_with('(') && lang_ops::find_matching_delim(after, 0, b'(', b')').is_some()
        })
}

fn is_route_registration_call(lang: &str, source: &str, callee: &HirExpr, args: &[HirArg]) -> bool {
    let leaf = match callee {
        HirExpr::Field { field, .. } => field.as_str(),
        HirExpr::Ident { name, .. } => name.as_str(),
        _ => return false,
    };
    if args.is_empty() {
        return false;
    }
    let low = leaf.to_ascii_lowercase();
    if matches!(low.as_str(), "createserver" | "handlefunc") {
        return true;
    }
    let has_path = args.first().is_some_and(|a| {
        matches!(&a.value, HirExpr::Lit { value: HirLiteral::Str(s), .. } if s.starts_with('/') || s == "*")
    });
    let has_multi_cb = args.iter().any(|a| {
        matches!(&a.value, HirExpr::Closure { params, span, .. } if lang_ops::recover_closure_params(lang, source, *span, params).len() >= 2)
    });
    if matches!(
        low.as_str(),
        "get" | "post" | "put" | "delete" | "patch" | "head" | "options" | "all" | "route"
    ) {
        let has_cb = args
            .iter()
            .any(|a| matches!(a.value, HirExpr::Closure { .. } | HirExpr::Ident { .. }));
        return (has_path && has_cb) || has_multi_cb;
    }
    low == "use" && (has_multi_cb || (has_path && args.len() >= 2))
}

fn value_union_type(left: MirType, right: MirType) -> MirType {
    if left == MirType::Str || right == MirType::Str {
        MirType::Str
    } else if left != MirType::Unknown {
        left
    } else {
        right
    }
}

fn arithmetic_binop_type(lv: &Operand, lt: MirType, rv: &Operand, rt: MirType) -> MirType {
    if (matches!(lv, Operand::ConstInt(..))
        && !matches!(rv, Operand::ConstInt(..))
        && rt.is_numeric())
        || (matches!(lv, Operand::ConstFloat(..))
            && !matches!(rv, Operand::ConstFloat(..))
            && rt.is_float())
    {
        return rt;
    }
    if lt != MirType::Unknown { lt } else { rt }
}

fn unwrap_ruby_scope_call<'e>(callee: &'e HirExpr, args: &'e [HirArg]) -> Option<&'e HirExpr> {
    if matches!(callee, HirExpr::Ident { .. })
        && let [a0] = args
        && let HirExpr::Call {
            callee: ic,
            args: ia,
            ..
        } = &a0.value
        && matches!(ic.as_ref(), HirExpr::Ident { name, .. } if name == "::")
        && let [ia0] = ia.as_slice()
    {
        return Some(&ia0.value);
    }
    None
}

fn unwrap_ruby_kw_arg(arg: &HirArg) -> Option<(&str, &HirExpr)> {
    if arg.name.is_none()
        && let HirExpr::Call {
            callee: kc,
            args: ka,
            ..
        } = &arg.value
        && let HirExpr::Ident { name: kw, .. } = kc.as_ref()
        && let [ka0] = ka.as_slice()
        && let HirExpr::Call {
            callee: cc,
            args: va,
            ..
        } = &ka0.value
        && matches!(cc.as_ref(), HirExpr::Ident { name, .. } if name == ":")
        && let [va0] = va.as_slice()
    {
        return Some((kw.as_str(), &va0.value));
    }
    None
}
