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

use ironoak_hir::{
    HirArg, HirClass, HirExpr, HirFile, HirFn, HirLiteral, HirParam, HirStmt, HirTarget, Span,
    UnaryOp,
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
    for f in &hir.functions {
        ctx.known_fn_names.insert(f.name.clone());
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
            let is_static = has_word(slice, "static");
            let init_const = init.as_ref().and_then(|e| ctx.try_eval_const_expr(e));
            for name in collect_target_names(target) {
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
    //    C++ `namespace Foo { ... }` blocks are NOT classes: register their variables as globals.
    for cls in &hir.classes {
        if lang == "cpp" && is_cpp_namespace(source, cls) {
            for f in &cls.fields {
                let init_const = f.init.as_ref().and_then(|e| ctx.try_eval_const_expr(e));
                let f_slice = slice_span(source, f.span);
                let is_static = has_word(f_slice, "static");
                let is_const = has_word(f_slice, "const") || has_word(f_slice, "constexpr");
                ctx.register_global(
                    f.name.clone(),
                    f.ty.as_deref(),
                    init_const,
                    is_const,
                    is_static,
                    span_tuple(f.span),
                );
            }
            continue;
        }
        ctx.register_class(cls);
    }
    ctx.propagate_inherited_fields();

    // 4. Lower all class methods, constructors, and C++ namespace free functions
    //    (skipping bodyless abstract/interface prototypes).
    for cls in &hir.classes {
        let is_ns = lang == "cpp" && is_cpp_namespace(source, cls);
        let is_rb_ctrl = lang == "ruby"
            && ctx
                .classes
                .iter()
                .find(|c| c.name == cls.name && c.span == span_tuple(cls.span))
                .is_some_and(|c| is_ruby_controller_bases(&c.bases));
        for method in &cls.methods {
            if method.body.is_empty() && !slice_span(source, method.span).contains('{') {
                continue;
            }
            if is_ns {
                let qname = if cls.name.is_empty() {
                    method.name.clone()
                } else {
                    format!("{}::{}", cls.name, method.name)
                };
                ctx.lower_free_function_with_qname(method, qname);
            } else if is_rb_ctrl
                && !method.is_constructor
                && method.name != "initialize"
                && is_ruby_method_public(source, cls.span, method.span)
            {
                let mut annotated = method.clone();
                if !annotated.annotations.iter().any(|a| a == "@controller") {
                    annotated.annotations.push("@controller".into());
                }
                ctx.lower_function(&annotated, Some(&cls.name));
            } else {
                ctx.lower_function(method, Some(&cls.name));
            }
        }
    }

    // 4b. Lower any C++ namespace functions hoisted from top-level `HirStmt::Block`s.
    for (func, ns_name) in &hoisted_ns_fns {
        if func.body.is_empty() && !slice_span(source, func.span).contains('{') {
            continue;
        }
        let qname = match ns_name {
            Some(ns) if !ns.is_empty() => format!("{ns}::{}", func.name),
            _ => func.name.clone(),
        };
        ctx.lower_free_function_with_qname(func, qname);
    }

    // 5. Lower all top-level functions (skipping bodyless C/C++/Rust `extern` prototypes).
    for func in &hir.functions {
        if func.body.is_empty() && !slice_span(source, func.span).contains('{') {
            continue;
        }
        ctx.lower_function(func, None);
    }

    // 6. Emit `<module>` entry function if there are executable top-level statements
    //    or top-level declarations with non-constant initializers.
    if should_emit_module_fn(lang, &effective_top_stmts, &ctx) {
        let end = source.len() as u32;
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
            span: Span::new(0, end),
        };
        ctx.lower_function(&mod_fn, None);
    }

    // Promote named functions passed to HTTP route/server registration calls to entrypoints.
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

/// Checks whether a C++ `HirClass` actually originated from a `namespace Foo { ... }` block.
fn is_cpp_namespace(source: &str, cls: &HirClass) -> bool {
    let slice = slice_span(source, cls.span).trim_start();
    let s = slice
        .strip_prefix("inline")
        .filter(|r| r.starts_with(char::is_whitespace))
        .map(str::trim_start)
        .unwrap_or(slice);
    s.starts_with("namespace")
        && !s
            .as_bytes()
            .get("namespace".len())
            .copied()
            .is_some_and(is_ident_continue)
}

/// Extracts the enclosing C++ namespace name (if any) immediately preceding a top-level `{ ... }`
/// block in `source`.
fn extract_preceding_namespace_name(source: &str, block_start: u32) -> Option<String> {
    let end = (block_start as usize).min(source.len());
    if !source.is_char_boundary(end) {
        return None;
    }
    let prefix = source[..end].trim_end();
    // Walk backward over a single optional identifier / qualified name before `{`.
    let ns_pos = prefix.rfind("namespace")?;
    let after_kw = &prefix[ns_pos + "namespace".len()..];
    if after_kw
        .as_bytes()
        .first()
        .copied()
        .is_some_and(is_ident_continue)
    {
        return None;
    }
    // Ensure there are no statement terminators (`;` or `}`) between `namespace` and `{`.
    if after_kw.contains(';') || after_kw.contains('}') {
        return None;
    }
    let name = after_kw.trim();
    if name.is_empty() {
        Some(String::new())
    } else if name.bytes().all(|b| is_ident_continue(b) || b == b':') {
        Some(name.to_string())
    } else {
        None
    }
}

/// Hoists free functions and globals from a C++ `HirStmt::Block` that belongs to a `namespace`.
fn collect_cpp_namespace_block_items(
    source: &str,
    stmt: &HirStmt,
    ctx: &mut ModuleCtx<'_>,
    out_fns: &mut Vec<(HirFn, Option<String>)>,
) -> bool {
    let HirStmt::Block { stmts, span } = stmt else {
        return false;
    };
    let has_local_fn = stmts.iter().any(|s| matches!(s, HirStmt::LocalFn(_)));
    let ns_name = extract_preceding_namespace_name(source, span.start);
    if ns_name.is_none() && !has_local_fn {
        return false;
    }
    for s in stmts {
        match s {
            HirStmt::LocalFn(hf) => {
                ctx.known_fn_names.insert(hf.name.clone());
                if let Some(ref ns) = ns_name
                    && !ns.is_empty()
                {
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
                let slice = slice_span(source, *vspan);
                let is_static = has_word(slice, "static");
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
    if top_stmts.is_empty() {
        return false;
    }
    let is_script_lang = matches!(
        lang,
        "php" | "php_only" | "python" | "javascript" | "typescript" | "ruby" | "bash"
    );
    if is_script_lang {
        return true;
    }
    top_stmts.iter().any(|s| match s {
        HirStmt::VarDecl { init: Some(e), .. } => ctx.try_eval_const_expr(e).is_none(),
        HirStmt::VarDecl { init: None, .. } => false,
        _ => true,
    })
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
                    .map(|t| parse_mir_type(self.lang, t))
                    .unwrap_or(MirType::Unknown);
            let init = f.init.as_ref().and_then(|e| self.try_eval_const_expr(e));
            field_names.insert(f.name.clone());
            if ty != MirType::Unknown {
                field_types.insert(f.name.clone(), ty.clone());
            }
            fields.push((f.name.clone(), ty, init));
        }

        let mut ctor_name = None;
        let mut methods = Vec::with_capacity(cls.methods.len());
        for m in &cls.methods {
            let qname = format!("{}::{}", cls.name, m.name);
            if ctor_name.is_none() && is_ctor_method(cls, m) {
                ctor_name = Some(qname.clone());
            }
            methods.push(qname);
        }

        if let Some(ref ctor) = ctor_name {
            self.class_ctors.insert(cls.name.clone(), ctor.clone());
        }
        self.class_fields.insert(cls.name.clone(), field_names);
        self.class_field_types.insert(cls.name.clone(), field_types);
        let mut bases = cls.bases.clone();
        if self.lang == "ruby"
            && let Some(full_base) = extract_ruby_superclass(self.source, cls.span)
        {
            if bases.is_empty() {
                bases.push(full_base);
            } else if !bases.iter().any(|b| b == &full_base) {
                if bases.len() == 1 && full_base.starts_with(&bases[0]) {
                    bases[0] = full_base;
                } else {
                    bases.push(full_base);
                }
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
                let mut inherited = Vec::new();
                let mut inherited_types = Vec::new();
                for b in bases {
                    let simple_base = b.rsplit(&[':', '.'][..]).next().unwrap_or(b);
                    if let Some(bf) = self.class_fields.get(simple_base) {
                        inherited.extend(bf.iter().cloned());
                    }
                    if let Some(bt) = self.class_field_types.get(simple_base) {
                        inherited_types.extend(bt.iter().map(|(k, v)| (k.clone(), v.clone())));
                    }
                }
                if let Some(entry) = self.class_fields.get_mut(name) {
                    for f in inherited {
                        if entry.insert(f) {
                            changed = true;
                        }
                    }
                }
                if let Some(ty_entry) = self.class_field_types.get_mut(name) {
                    for (k, v) in inherited_types {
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
        let raw = self.defines.get(name)?;
        let val = strip_outer_parens(raw.trim());
        if let Some(op) = parse_c_literal_operand(val) {
            return Some(op);
        }
        if is_simple_ident(val) {
            return self.eval_define_const_only(val, depth + 1);
        }
        eval_const_int_expr(val, &self.defines, depth + 1).map(|v| {
            Operand::ConstInt(
                v,
                MirType::Int {
                    bits: 64,
                    signed: true,
                },
            )
        })
    }

    fn lower_function(&mut self, hf: &HirFn, enclosing_class: Option<&str>) -> FnId {
        let class_name = enclosing_class
            .map(str::to_string)
            .or_else(|| hf.class_name.clone());
        let qualified_name = match &class_name {
            Some(cls) => format!("{cls}::{}", hf.name),
            None => hf.name.clone(),
        };
        self.lower_function_inner(hf, class_name, qualified_name, false)
    }

    fn lower_function_with_qname(
        &mut self,
        hf: &HirFn,
        class_name: Option<String>,
        qualified_name: String,
    ) -> FnId {
        self.lower_function_inner(hf, class_name, qualified_name, false)
    }

    /// Lowers a free function inside a C++ `namespace Foo { ... }`:
    /// `is_method = false`, `is_constructor = false`, and NO implicit `this` at `LocalId(0)`.
    fn lower_free_function_with_qname(&mut self, hf: &HirFn, qualified_name: String) -> FnId {
        self.lower_function_inner(hf, None, qualified_name, true)
    }

    fn lower_function_inner(
        &mut self,
        hf: &HirFn,
        class_name: Option<String>,
        qualified_name: String,
        force_free_fn: bool,
    ) -> FnId {
        let fn_id = FnId(self.functions.len() as u32);
        // Reserve slot so nested LocalFns / Closures get deterministic subsequent FnIds.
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
            .map(|t| parse_mir_type(self.lang, t))
            .unwrap_or(MirType::Unknown);

        let is_test = has_test_annotation(&hf.annotations);

        self.functions.push(MirFn {
            id: fn_id,
            file_id: self.file_id,
            name: hf.name.clone(),
            class_name: class_name.clone(),
            qualified_name: qualified_name.clone(),
            params: Vec::new(),
            return_ty: return_ty.clone(),
            annotations: hf.annotations.clone(),
            is_method,
            is_constructor: is_ctor,
            is_async: hf.is_async,
            is_test,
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
        slot.params = params;
        slot.locals = locals;
        slot.blocks = blocks;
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
                let this_id = self.alloc_local(LocalDecl {
                    name: "this".into(),
                    ty: MirType::Aggregate,
                    type_name: self.class_name.clone(),
                    is_param: true,
                    is_ref_param: false,
                    is_const: true,
                    is_union: false,
                    stack_array_len: None,
                    span: self.fn_span,
                });
                self.params.push(this_id);
                self.bind_name("this", this_id);
                self.bind_name("self", this_id);
                self.bind_name("$this", this_id);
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
            let raw_ty = p.ty.as_deref().unwrap_or("");
            let is_ref = is_ref_param(self.mctx.lang, raw_ty, &p.name, p_slice);
            let is_fn_ptr =
                raw_ty.contains("(*") || p.name.contains("(*") || p_slice.contains("(*");
            let mut ty = parse_mir_type(self.mctx.lang, raw_ty);
            // C/C++ pointer declarator (`const char *user_key`, `int *p`) where `*` lives on
            // the declarator rather than the type specifier: preserve `MirType::Ptr`!
            if matches!(self.mctx.lang, "c" | "cpp")
                && !is_fn_ptr
                && !raw_ty.contains('*')
                && !raw_ty.contains('[')
                && (p.name.contains('*') || p_slice.contains('*'))
            {
                let elem_bits = ty
                    .byte_width()
                    .filter(|&b| b > 0)
                    .and_then(|b| u8::try_from(b * 8).ok());
                ty = MirType::Ptr { elem_bits };
            }
            if ty == MirType::Unknown && is_fn_ptr {
                ty = MirType::Ptr { elem_bits: None };
            }
            let is_union = is_union_type(&self.mctx.unions, raw_ty);

            let type_name = if matches!(self.mctx.lang, "c" | "cpp")
                && matches!(ty, MirType::Ptr { .. })
                && !raw_ty.trim().is_empty()
                && !raw_ty.contains('*')
            {
                Some(format!("{} *", raw_ty.trim()))
            } else {
                (!raw_ty.trim().is_empty()).then(|| raw_ty.trim().to_string())
            };
            let id = self.alloc_local(LocalDecl {
                name: clean_name.clone(),
                ty,
                type_name,
                is_param: true,
                is_ref_param: is_ref,
                is_const: false,
                is_union,
                stack_array_len: None,
                span: span_tuple(p.span),
            });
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
                self.bind_name("this", id);
                self.bind_name("self", id);
                self.bind_name("$this", id);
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
                let id = self.alloc_local(LocalDecl {
                    name: name.to_string(),
                    ty: MirType::Aggregate,
                    type_name: Some(ty_name.to_string()),
                    is_param: true,
                    is_ref_param: false,
                    is_const: true,
                    is_union: false,
                    stack_array_len: None,
                    span: self.fn_span,
                });
                self.bind_name(name, id);
            }
        }
    }

    fn alloc_local(&mut self, spec: LocalDecl) -> LocalId {
        let id = LocalId(self.locals.len() as u32);
        self.locals.push(MirLocal {
            id,
            name: spec.name,
            ty: spec.ty,
            type_name: spec.type_name,
            is_param: spec.is_param,
            is_ref_param: spec.is_ref_param,
            is_const: spec.is_const,
            is_union: spec.is_union,
            stack_array_len: spec.stack_array_len,
            span: spec.span,
        });
        id
    }

    fn alloc_temp(&mut self, ty: MirType, span: (u32, u32)) -> LocalId {
        let idx = self.temp_counter;
        self.temp_counter += 1;
        self.alloc_local(LocalDecl {
            name: format!("_t{idx}"),
            ty,
            type_name: None,
            is_param: false,
            is_ref_param: false,
            is_const: false,
            is_union: false,
            stack_array_len: None,
            span,
        })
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
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name.to_string(), id);
        }
    }

    fn lookup_local(&self, name: &str) -> Option<LocalId> {
        for scope in self.scopes.iter().rev() {
            if let Some(&id) = scope.get(name) {
                return Some(id);
            }
        }
        None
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
        self.cur_bb = bb;
        self.terminated = false;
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
            self.blocks[self.cur_bb.index()].term = term;
            self.terminated = true;
        }
    }

    fn finish(mut self) -> (Vec<LocalId>, Vec<MirLocal>, Vec<BasicBlock>) {
        if !self.terminated {
            let end = self.fn_span.1;
            self.terminate(MirTerm::Return(None, (end, end)));
        }
        (self.params, self.locals, self.blocks)
    }
}

// =============================================================================
// Shared Pure Syntactic Utility Helpers
// =============================================================================

/// Language-aware wrapper over [`MirType::from_type_str`] preserving exact signedness
/// and bit-width for language primitives (notably Java/Kotlin signed 8-bit `byte`/`Byte`
/// vs C# unsigned 8-bit `byte`, and Java `Character`).
fn parse_mir_type(lang: &str, raw_ty: &str) -> MirType {
    let trimmed = raw_ty.trim();
    if trimmed.is_empty() {
        return MirType::Unknown;
    }
    let trimmed = if lang == "csharp" {
        trimmed.strip_prefix("System.").unwrap_or(trimmed)
    } else if lang == "java" {
        trimmed.strip_prefix("java.lang.").unwrap_or(trimmed)
    } else {
        trimmed
    };
    if lang == "csharp" && !trimmed.contains('[') && !trimmed.contains('*') {
        let stripped = trimmed.trim_end_matches('?').trim();
        let base = stripped
            .split_whitespace()
            .rfind(|tok| {
                !matches!(
                    *tok,
                    "public"
                        | "private"
                        | "protected"
                        | "static"
                        | "readonly"
                        | "const"
                        | "ref"
                        | "out"
                        | "in"
                )
            })
            .unwrap_or("");
        if base == "Char" {
            return MirType::Int {
                bits: 16,
                signed: false,
            };
        }
    }
    if matches!(lang, "java" | "kotlin") && !trimmed.contains('[') && !trimmed.contains('*') {
        let stripped = trimmed.trim_end_matches('?').trim();
        let base = stripped
            .split_whitespace()
            .rfind(|tok| {
                !matches!(
                    *tok,
                    "final"
                        | "public"
                        | "private"
                        | "protected"
                        | "static"
                        | "volatile"
                        | "transient"
                        | "const"
                        | "val"
                        | "var"
                )
            })
            .unwrap_or("");
        if matches!(base, "byte" | "Byte") {
            return MirType::Int {
                bits: 8,
                signed: true,
            };
        }
        if lang == "java" && base == "Character" {
            return MirType::Int {
                bits: 16,
                signed: false,
            };
        }
    }
    MirType::from_type_str(lang, trimmed)
}

/// Returns `true` strictly when explicit test-framework annotations/decorators are present
/// (`@pytest.mark.*`, `@Test`, `#[test]`, `[Fact]`, `[Theory]`, `[TestMethod]`).
/// Unannotated functions merely named `test_*` are NEVER skipped.
fn has_test_annotation(annotations: &[String]) -> bool {
    annotations.iter().any(|ann| {
        let low = ann
            .trim()
            .trim_start_matches('@')
            .trim_start_matches("#[")
            .trim_start_matches('[')
            .trim_end_matches(']')
            .split('(')
            .next()
            .unwrap_or("")
            .trim()
            .to_ascii_lowercase();
        if low.contains("pytest") {
            return true;
        }
        let leaf = low.rsplit(['.', ':', ' ']).next().unwrap_or("");
        matches!(
            leaf,
            "test"
                | "fact"
                | "theory"
                | "testmethod"
                | "parameterizedtest"
                | "repeatedtest"
                | "unittest"
        )
    })
}

#[inline]
fn span_tuple(s: Span) -> (u32, u32) {
    (s.start, s.end)
}

fn slice_span(source: &str, span: Span) -> &str {
    let start = span.start as usize;
    let end = (span.end as usize).min(source.len());
    if start <= end && source.is_char_boundary(start) && source.is_char_boundary(end) {
        &source[start..end]
    } else {
        ""
    }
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
        HirTarget::Destructure(items) => {
            for item in items {
                out.extend(collect_target_names(item));
            }
        }
        HirTarget::Field { .. } | HirTarget::Index { .. } | HirTarget::Wildcard => {}
    }
    out
}

fn clean_param_name(raw: &str) -> String {
    let s = raw.trim();
    if let Some(lp) = s.find("(*") {
        let rest = s[lp + 2..].trim_start();
        let nlen = rest.bytes().take_while(|&b| is_ident_continue(b)).count();
        if nlen > 0 {
            return rest[..nlen].to_string();
        }
    }
    s.trim_start_matches(&['&', '*', '$'][..])
        .trim()
        .to_string()
}

fn clean_var_name(raw: &str) -> String {
    let s = raw.trim();
    if let Some(lp) = s.find("(*") {
        let rest = s[lp + 2..].trim_start();
        let nlen = rest.bytes().take_while(|&b| is_ident_continue(b)).count();
        if nlen > 0 {
            return rest[..nlen].to_string();
        }
    }
    s.trim_start_matches(&['&', '*'][..]).trim().to_string()
}

fn is_ref_param(lang: &str, raw_ty: &str, raw_name: &str, slice: &str) -> bool {
    match lang {
        "cpp" => contains_single_amp(raw_ty) || contains_single_amp(slice),
        "csharp" => {
            has_word(raw_ty, "ref")
                || has_word(raw_ty, "out")
                || has_word(slice, "ref")
                || has_word(slice, "out")
        }
        "php" | "php_only" => {
            raw_name.trim_start().starts_with('&')
                || contains_single_amp(raw_ty)
                || slice.contains("&$")
        }
        _ => false,
    }
}

fn is_ref_local(lang: &str, raw_ty: &str, decl_slice: &str) -> bool {
    if lang != "cpp" {
        return false;
    }
    if contains_single_amp(raw_ty) {
        return true;
    }
    // Check only the declaration LHS before `=` so `int x = a & b;` is never misclassified.
    let lhs = decl_slice.split('=').next().unwrap_or(decl_slice);
    contains_single_amp(lhs)
}

fn has_word(s: &str, word: &str) -> bool {
    s.split(|c: char| !c.is_alphanumeric() && c != '_')
        .any(|tok| tok == word)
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
    let start = cls_span.start as usize;
    let mstart = (method_span.start as usize).min(source.len());
    if start >= mstart || !source.is_char_boundary(start) || !source.is_char_boundary(mstart) {
        return true;
    }
    let line_prefix = source[start..mstart]
        .rsplit('\n')
        .next()
        .unwrap_or("")
        .trim();
    if matches!(line_prefix, "private" | "protected") {
        return false;
    }
    let (mut depth, mut is_public, mut first) = (0i32, true, true);
    for raw_line in source[start..mstart].lines() {
        let line = raw_line.split('#').next().unwrap_or("").trim();
        if first {
            first = false;
            continue;
        }
        if line.is_empty() {
            continue;
        }
        let kw = line
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .next()
            .unwrap_or("");
        if depth == 0 {
            match kw {
                "private" | "protected" if line == kw => is_public = false,
                "public" if line == kw => is_public = true,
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

/// Detects HTTP route / server handler registration calls (`*.get("/...", fn)`, `*.post(...)`,
/// `*.put(...)`, `*.delete(...)`, `*.patch(...)`, `*.use(...)`, `*.all(...)`,
/// `createServer(fn)`, `http.HandleFunc("/...", fn)`).
fn is_route_registration_call(lang: &str, source: &str, callee: &HirExpr, args: &[HirArg]) -> bool {
    if args.is_empty() {
        return false;
    }
    let leaf = match callee {
        HirExpr::Field { field, .. } => field.as_str(),
        HirExpr::Ident { name, .. } => name.as_str(),
        _ => return false,
    };
    let low = leaf.to_ascii_lowercase();
    if matches!(low.as_str(), "createserver" | "handlefunc") {
        return true;
    }
    let has_path = args.first().is_some_and(|a| {
        matches!(
            &a.value,
            HirExpr::Lit { value: HirLiteral::Str(s), .. } if s.starts_with('/') || s == "*"
        )
    });
    let has_multi_cb = args.iter().any(|a| {
        matches!(&a.value, HirExpr::Closure { params, span, .. }
            if lang_ops::recover_closure_params(lang, source, *span, params).len() >= 2)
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
        && args.len() == 1
        && let HirExpr::Call {
            callee: ic,
            args: ia,
            ..
        } = &args[0].value
        && matches!(ic.as_ref(), HirExpr::Ident { name, .. } if name == "::")
        && ia.len() == 1
    {
        return Some(&ia[0].value);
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
        && ka.len() == 1
        && let HirExpr::Call {
            callee: cc,
            args: va,
            ..
        } = &ka[0].value
        && matches!(cc.as_ref(), HirExpr::Ident { name, .. } if name == ":")
        && va.len() == 1
    {
        return Some((kw.as_str(), &va[0].value));
    }
    None
}
