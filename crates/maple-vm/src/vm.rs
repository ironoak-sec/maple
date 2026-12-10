//! Core Polyglot Concolic HIR Micro-Execution Virtual Machine (`Maple-MVM`).
//!
//! Executes [`ironoak_hir::HirFile`] functions directly on dual concolic values
//! (`CVal`) with real region memory, call frames, heap objects, loop induction
//! boundary jumping, C/C++ `#define` & immutable-global constant propagation,
//! directed branch flipping, and Paired Differential Noninterference verification.

use std::collections::{HashMap, HashSet};

use ironoak_hir::{
    AssignOp, BinOp, HirArg, HirClass, HirExpr, HirFile, HirFn, HirLiteral, HirStmt, HirTarget,
    Span, UnaryOp,
};

use crate::oracle::{SinkGrammar, check_noninterference};
use crate::solver::{
    CompiledRegex, NumericStrategy, ObservedBranch, WorldPlan, enqueue_flipped_worlds,
};
use crate::stdlib::{
    FilterVarResult, exec_addslashes, exec_base64_decode, exec_base64_encode, exec_escapeshellcmd,
    exec_html_escape, exec_ldap_escape, exec_php_filter_var, exec_regex_replace, exec_shell_quote,
    exec_sprintf, exec_strip_tags, exec_urldecode, exec_urlencode, is_external_source_call,
    is_source_ident_or_base, lookup_sink_spec, numeric_parse_target,
};
use crate::value::{
    AllocKind, CVal, Concrete, InitState, NumType, ObjId, Provenance, Region, RegionId, SymId,
    VmObj,
};

// Strict execution budgets guaranteeing linear-time scanning across 200K+ files.
const MAX_STEPS_PER_RUN: usize = 1_500;
const MAX_CALL_DEPTH: usize = 6;
const MAX_EXPR_DEPTH: usize = 48;
const MAX_LOOP_CONCRETE_ITERS: usize = 6;
const MAX_WORLDS_PER_FN: usize = 8;
const MAX_STRING_LEN: usize = 4_096;
const MAX_REGIONS: usize = 256;
const MAX_OBJECTS: usize = 256;
const MAX_UNBOUNDED_ALLOC: i128 = 1_000_000;
const MAX_UNBOUNDED_LOOP: i128 = 10_000;

/// Optional host-document wrapper for embedded template sinks (e.g. PHP-in-HTML `<style>`/`<script>`).
#[derive(Clone, Debug)]
pub struct HostSinkWrapper {
    pub prefix: String,
    pub suffix: String,
}

/// Callback or lookup map providing enclosing host-document context at a byte offset.
pub type HostContextLookup<'a> = &'a dyn Fn(u32) -> Option<HostSinkWrapper>;

/// Proof-carrying vulnerability observed live during Maple-MVM execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VmFinding {
    /// Canonical Maple built-in SAST `rule_id` (`1..=39`).
    pub rule_id: u32,
    /// Exact UTF-8 byte span `(start, end)` of the fault or sink operation.
    pub span: (u32, u32),
    /// Concrete counterexample input & trace proving the fault or AST divergence.
    pub witness: String,
    /// Human-readable diagnostic including the concrete witness.
    pub message: String,
}

/// Control-flow signal returned by statement execution.
enum Flow {
    Normal,
    Return(CVal),
    Break,
    Continue,
    Throw,
    BudgetExhausted,
}

/// Pre-indexed file-level symbols, C/C++ `#define` aliases, and immutable globals.
pub(crate) struct FileIndex<'a> {
    pub(crate) lang: &'static str,
    defines: HashMap<String, String>,
    pub(crate) immutable_globals: HashMap<String, CVal>,
    global_types: HashMap<String, NumType>,
    /// `fn_name_lower -> &HirFn` for top-level functions
    top_fns: HashMap<String, &'a HirFn>,
    /// `(class_lower, method_lower) -> &HirFn`
    class_methods: HashMap<(String, String), &'a HirFn>,
    /// `method_lower -> &HirFn` when unique within the file
    unique_methods: HashMap<String, &'a HirFn>,
    /// `class_lower -> &HirClass`
    classes: HashMap<String, &'a HirClass>,
}

impl<'a> FileIndex<'a> {
    pub(crate) fn build(hir: &'a HirFile, source: &str) -> Self {
        let defines = if matches!(hir.language, "c" | "cpp") {
            extract_c_defines(source)
        } else {
            HashMap::new()
        };

        // Track every identifier that is ever assigned to anywhere in the file so we ONLY
        // propagate genuinely immutable globals/statics (standard Wegman-Zadeck SCCP).
        let mut assigned: HashSet<String> = HashSet::new();
        for f in &hir.functions {
            collect_assigned_names(&f.body, &mut assigned);
        }
        for c in &hir.classes {
            for m in &c.methods {
                collect_assigned_names(&m.body, &mut assigned);
            }
        }
        collect_assigned_names(&hir.top_stmts, &mut assigned);

        let mut immutable_globals = HashMap::new();
        let mut global_types = HashMap::new();

        for (k, lit) in &hir.consts {
            if let Some(cv) = eval_literal_simple(lit) {
                immutable_globals.insert(k.clone(), cv);
            }
        }
        for stmt in &hir.top_stmts {
            if let HirStmt::VarDecl {
                target: HirTarget::Ident(name),
                ty,
                init,
                ..
            } = stmt
            {
                if let Some(t) = ty.as_deref().and_then(|s| NumType::parse(s, hir.language)) {
                    global_types.insert(name.clone(), t);
                }
                if !assigned.contains(name)
                    && let Some(expr) = init
                    && let Some(cv) = eval_const_expr(expr, hir.language)
                {
                    immutable_globals.insert(name.clone(), cv);
                }
            }
        }
        for c in &hir.classes {
            for fld in &c.fields {
                if let Some(t) = fld
                    .ty
                    .as_deref()
                    .and_then(|s| NumType::parse(s, hir.language))
                {
                    global_types.insert(fld.name.clone(), t);
                }
                if (fld.is_const || !assigned.contains(&fld.name))
                    && let Some(expr) = &fld.init
                    && let Some(cv) = eval_const_expr(expr, hir.language)
                {
                    immutable_globals.insert(fld.name.clone(), cv.clone());
                    immutable_globals.insert(format!("{}.{}", c.name, fld.name), cv);
                }
            }
        }

        let mut top_fns = HashMap::new();
        for f in &hir.functions {
            if !f.body.is_empty() {
                top_fns.insert(f.name.to_ascii_lowercase(), f);
            }
        }

        let mut classes = HashMap::new();
        let mut class_methods = HashMap::new();
        let mut method_counts: HashMap<String, usize> = HashMap::new();
        let mut method_last: HashMap<String, &'a HirFn> = HashMap::new();
        for c in &hir.classes {
            let clow = c.name.to_ascii_lowercase();
            classes.insert(clow.clone(), c);
            for m in &c.methods {
                if m.body.is_empty() {
                    continue;
                }
                let mlow = m.name.to_ascii_lowercase();
                class_methods.insert((clow.clone(), mlow.clone()), m);
                *method_counts.entry(mlow.clone()).or_insert(0) += 1;
                method_last.insert(mlow, m);
            }
        }
        let mut unique_methods = HashMap::new();
        for (mlow, count) in method_counts {
            if count == 1
                && let Some(m) = method_last.get(&mlow)
            {
                unique_methods.insert(mlow, *m);
            }
        }

        Self {
            lang: hir.language,
            defines,
            immutable_globals,
            global_types,
            top_fns,
            class_methods,
            unique_methods,
            classes,
        }
    }

    /// Expands a C/C++ object-like `#define` alias chain (up to 4 hops).
    pub(crate) fn resolve_define<'b>(&'b self, ident: &'b str) -> &'b str {
        let mut cur = ident;
        for _ in 0..4 {
            if let Some(next) = self.defines.get(cur) {
                cur = next.as_str();
            } else {
                break;
            }
        }
        cur
    }

    /// Returns true if a top-level function or class method with `method_lower` is defined in this file.
    pub(crate) fn has_local_callable(&self, method_lower: &str) -> bool {
        self.top_fns.contains_key(method_lower)
            || self.unique_methods.contains_key(method_lower)
            || self.class_methods.keys().any(|(_, m)| m == method_lower)
    }
}

/// Extracts simple object-like C/C++ `#define NAME VALUE` definitions from source text.
fn extract_c_defines(source: &str) -> HashMap<String, String> {
    let mut map = HashMap::new();
    for line in source.lines() {
        let trimmed = line.trim_start();
        let Some(rest) = trimmed.strip_prefix("#define") else {
            continue;
        };
        if !rest.starts_with([' ', '\t']) {
            continue;
        }
        let rest = rest.trim();
        let mut parts = rest.splitn(2, |c: char| c.is_whitespace());
        let Some(name) = parts.next() else {
            continue;
        };
        // Skip function-like macros `#define FOO(x) ...`
        if name.is_empty() || name.contains('(') {
            continue;
        }
        let Some(val_raw) = parts.next() else {
            continue;
        };
        let val = val_raw
            .split("//")
            .next()
            .unwrap_or("")
            .split("/*")
            .next()
            .unwrap_or("")
            .trim();
        // Keep clean single-token identifier or integer constant aliases
        if !val.is_empty() && !val.contains(' ') && !val.contains('\\') && val.len() <= 64 {
            map.insert(name.to_string(), val.to_string());
        }
    }
    map
}

fn collect_assigned_names(stmts: &[HirStmt], out: &mut HashSet<String>) {
    for stmt in stmts {
        match stmt {
            HirStmt::Assign { target, .. } => collect_target_names(target, out),
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_assigned_names(then_body, out);
                collect_assigned_names(else_body, out);
            }
            HirStmt::Switch { arms, default, .. } => {
                for a in arms {
                    collect_assigned_names(&a.body, out);
                }
                collect_assigned_names(default, out);
            }
            HirStmt::Loop {
                init, update, body, ..
            } => {
                if let Some(s) = init {
                    collect_assigned_names(std::slice::from_ref(s), out);
                }
                if let Some(s) = update {
                    collect_assigned_names(std::slice::from_ref(s), out);
                }
                collect_assigned_names(body, out);
            }
            HirStmt::Try {
                body,
                catches,
                finally,
                ..
            } => {
                collect_assigned_names(body, out);
                for c in catches {
                    collect_assigned_names(&c.body, out);
                }
                collect_assigned_names(finally, out);
            }
            HirStmt::Block { stmts, .. } => collect_assigned_names(stmts, out),
            HirStmt::LocalFn(f) => collect_assigned_names(&f.body, out),
            _ => {}
        }
    }
}

pub(crate) fn collect_target_names(target: &HirTarget, out: &mut HashSet<String>) {
    match target {
        HirTarget::Ident(n) => {
            out.insert(n.clone());
        }
        HirTarget::Field { field, .. } => {
            out.insert(field.clone());
        }
        HirTarget::Destructure(items) => {
            for t in items {
                collect_target_names(t, out);
            }
        }
        _ => {}
    }
}

fn eval_literal_simple(lit: &HirLiteral) -> Option<CVal> {
    match lit {
        HirLiteral::Int(n) => Some(CVal::int_val(i128::from(*n), NumType::I32)),
        HirLiteral::Float(f) => Some(CVal::float_val(*f, NumType::F64)),
        HirLiteral::Bool(b) => Some(CVal::bool_val(*b)),
        HirLiteral::Null => Some(CVal::null()),
        HirLiteral::Str(s) => Some(CVal::str_val(s.clone())),
        HirLiteral::Regex { pattern, .. } => Some(CVal::str_val(pattern.clone())),
    }
}

fn eval_const_expr(expr: &HirExpr, lang: &str) -> Option<CVal> {
    match expr {
        HirExpr::Lit { value, .. } => eval_literal_simple(value),
        HirExpr::Unary {
            op: UnaryOp::Neg,
            operand,
            ..
        } => {
            let v = eval_const_expr(operand, lang)?;
            match v.concrete {
                Concrete::Int { val, ty } => Some(CVal::int_val(val.saturating_neg(), ty)),
                Concrete::Float { val, ty } => Some(CVal::float_val(-val, ty)),
                _ => None,
            }
        }
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => {
            let v = eval_const_expr(operand, lang)?;
            v.as_bool().map(|b| CVal::bool_val(!b))
        }
        HirExpr::Cast { expr, ty, .. } => {
            let v = eval_const_expr(expr, lang)?;
            if let Some(nt) = NumType::parse(ty, lang)
                && let Some((n, _)) = v.as_int()
            {
                return Some(CVal::int_val(n, nt));
            }
            Some(v)
        }
        _ => None,
    }
}

/// Concrete sink observation recorded during a single VM execution world.
#[derive(Clone, Debug)]
struct SinkObservation {
    span: (u32, u32),
    grammar: SinkGrammar,
    concrete_out: String,
    tainted: bool,
}

/// Live VM state for a single concolic execution world.
struct Vm<'a> {
    index: &'a FileIndex<'a>,
    host_lookup: Option<HostContextLookup<'a>>,
    plan: WorldPlan,
    /// Local variable frames (`frames[0]` = globals/fields, `frames.last()` = active call).
    frames: Vec<HashMap<String, CVal>>,
    var_types: Vec<HashMap<String, NumType>>,
    this_stack: Vec<Option<ObjId>>,
    regions: Vec<Region>,
    objects: Vec<VmObj>,
    next_sym_id: u32,
    steps: usize,
    step_limit: usize,
    call_depth: usize,
    expr_depth: usize,
    /// Consistent truth assignments observed for unknown branch predicates in this world.
    branch_cache: HashMap<String, bool>,
    observed_branches: Vec<ObservedBranch>,
    sink_obs: Vec<SinkObservation>,
    faults: Vec<VmFinding>,
    /// Variables that appear on the LHS of any assignment (or macro/for-init) in the current function.
    assigned_in_current_fn: HashSet<String>,
}

impl<'a> Vm<'a> {
    fn new(
        index: &'a FileIndex<'a>,
        host_lookup: Option<HostContextLookup<'a>>,
        plan: WorldPlan,
    ) -> Self {
        let mut globals = index.immutable_globals.clone();
        // Seed well-known language constants (e.g., `INT_MAX`, `Integer.MAX_VALUE`, `int.MaxValue`)
        globals.insert(
            "INT_MAX".into(),
            CVal::int_val(i32::MAX as i128, NumType::I32),
        );
        globals.insert(
            "INT_MIN".into(),
            CVal::int_val(i32::MIN as i128, NumType::I32),
        );
        globals.insert(
            "SHRT_MAX".into(),
            CVal::int_val(i16::MAX as i128, NumType::I16),
        );
        globals.insert(
            "SHRT_MIN".into(),
            CVal::int_val(i16::MIN as i128, NumType::I16),
        );
        globals.insert(
            "CHAR_MAX".into(),
            CVal::int_val(i8::MAX as i128, NumType::I8),
        );
        globals.insert(
            "CHAR_MIN".into(),
            CVal::int_val(i8::MIN as i128, NumType::I8),
        );
        globals.insert(
            "LLONG_MAX".into(),
            CVal::int_val(i64::MAX as i128, NumType::I64),
        );
        globals.insert(
            "LLONG_MIN".into(),
            CVal::int_val(i64::MIN as i128, NumType::I64),
        );
        globals.insert(
            "UINT_MAX".into(),
            CVal::int_val(u32::MAX as i128, NumType::U32),
        );
        globals.insert(
            "ULONG_MAX".into(),
            CVal::int_val(u64::MAX as i128, NumType::U64),
        );
        globals.insert("true".into(), CVal::bool_val(true));
        globals.insert("false".into(), CVal::bool_val(false));
        globals.insert("NULL".into(), CVal::null());
        globals.insert("nullptr".into(), CVal::null());

        let branch_cache = plan.branch_truths.clone();
        Self {
            index,
            host_lookup,
            plan,
            frames: vec![globals],
            var_types: vec![index.global_types.clone()],
            this_stack: vec![None],
            regions: Vec::new(),
            objects: Vec::new(),
            next_sym_id: 1,
            steps: 0,
            step_limit: MAX_STEPS_PER_RUN,
            call_depth: 0,
            expr_depth: 0,
            branch_cache,
            observed_branches: Vec::new(),
            sink_obs: Vec::new(),
            faults: Vec::new(),
            assigned_in_current_fn: HashSet::new(),
        }
    }

    #[inline]
    fn tick(&mut self) -> bool {
        self.steps += 1;
        self.steps <= self.step_limit
    }

    fn alloc_sym_id(&mut self) -> SymId {
        let id = SymId(self.next_sym_id);
        self.next_sym_id += 1;
        id
    }

    fn fresh_sym_int(&mut self, ty: NumType, label: &str) -> CVal {
        let sym_id = self.alloc_sym_id();
        let val = self
            .plan
            .int_overrides
            .get(&sym_id.0)
            .copied()
            .or_else(|| self.plan.int_name_overrides.get(label).copied())
            .unwrap_or_else(|| self.plan.numeric.seed_int(ty));
        CVal::sym_int(sym_id, label, val, ty)
    }

    fn fresh_sym_float(&mut self, ty: NumType, label: &str) -> CVal {
        let sym_id = self.alloc_sym_id();
        let val = self.plan.numeric.seed_float();
        CVal::sym_float(sym_id, label, val, ty)
    }

    fn fresh_sym_str(&mut self, label: &str) -> CVal {
        let sym_id = self.alloc_sym_id();
        let val = self
            .plan
            .str_overrides
            .get(&sym_id.0)
            .cloned()
            .or_else(|| self.plan.str_name_overrides.get(label).cloned())
            .unwrap_or_else(|| self.plan.string_probe.clone());
        CVal::sym_str(sym_id, label, val)
    }

    fn alloc_region(
        &mut self,
        kind: AllocKind,
        cap: i128,
        elem_bytes: i128,
        init: InitState,
        span: Span,
    ) -> Option<RegionId> {
        if self.regions.len() >= MAX_REGIONS {
            return None;
        }
        let id = RegionId(self.regions.len() as u32);
        self.regions.push(Region {
            id,
            kind,
            cap,
            elem_bytes: elem_bytes.max(1),
            alive: true,
            init,
            content_len: None,
            text: None,
            tainted_contents: false,
            elems: HashMap::new(),
            alloc_span: (span.start, span.end),
            free_span: None,
        });
        Some(id)
    }

    fn alloc_obj(&mut self, class_name: Option<String>) -> Option<ObjId> {
        if self.objects.len() >= MAX_OBJECTS {
            return None;
        }
        let id = ObjId(self.objects.len() as u32);
        let mut obj = VmObj {
            class_name: class_name.clone(),
            ..VmObj::default()
        };
        if let Some(cname) = class_name
            && let Some(cls) = self.index.classes.get(&cname.to_ascii_lowercase())
        {
            for fld in &cls.fields {
                let init_val = fld
                    .init
                    .as_ref()
                    .and_then(|e| eval_const_expr(e, self.index.lang))
                    .unwrap_or_else(CVal::null);
                obj.fields.insert(fld.name.clone(), init_val);
            }
        }
        self.objects.push(obj);
        Some(id)
    }

    fn record_fault(&mut self, rule_id: u32, span: Span, witness: String, msg: String) {
        if self.plan.is_benign_run {
            // Benign run is only for differential noninterference baseline unless it's a concrete fault
            // Wait: concrete faults (e.g., null deref, stack free) are STILL valid in any run,
            // so we only skip fault recording when running solely as the differential string baseline.
            return;
        }
        let key = (rule_id, span.start, span.end);
        if self
            .faults
            .iter()
            .any(|f| (f.rule_id, f.span.0, f.span.1) == key)
        {
            return;
        }
        self.faults.push(VmFinding {
            rule_id,
            span: (span.start, span.end),
            witness,
            message: msg,
        });
    }

    fn get_var(&self, name: &str) -> Option<CVal> {
        if let Some(frame) = self.frames.last()
            && let Some(v) = frame.get(name)
        {
            return Some(v.clone());
        }
        if let Some(Some(this_id)) = self.this_stack.last()
            && let Some(obj) = self.objects.get(this_id.0 as usize)
            && let Some(v) = obj.fields.get(name)
        {
            return Some(v.clone());
        }
        self.frames.first().and_then(|g| g.get(name).cloned())
    }

    fn set_local(&mut self, name: String, val: CVal) {
        if let Some(frame) = self.frames.last_mut() {
            frame.insert(name, val);
        }
    }

    fn assign_var(&mut self, name: &str, val: CVal) {
        // Update active frame if present
        if let Some(frame) = self.frames.last_mut()
            && frame.contains_key(name)
        {
            frame.insert(name.to_string(), val);
            return;
        }
        // Update `this` class field if present on active object
        if let Some(Some(this_id)) = self.this_stack.last().copied()
            && let Some(obj) = self.objects.get_mut(this_id.0 as usize)
            && obj.fields.contains_key(name)
        {
            obj.fields.insert(name.to_string(), val);
            return;
        }
        // Update global frame if present
        if self.frames.len() > 1 && self.frames[0].contains_key(name) {
            self.frames[0].insert(name.to_string(), val);
            return;
        }
        // Otherwise bind in active frame
        self.set_local(name.to_string(), val);
    }

    fn get_var_type(&self, name: &str) -> Option<NumType> {
        if let Some(vt) = self.var_types.last()
            && let Some(&ty) = vt.get(name)
        {
            return Some(ty);
        }
        self.var_types.first().and_then(|vt| vt.get(name).copied())
    }

    fn set_var_type(&mut self, name: String, ty: NumType) {
        if let Some(vt) = self.var_types.last_mut() {
            vt.insert(name, ty);
        }
    }

    /// Runs a function body in a fresh frame (handling `this` binding for class methods).
    fn exec_fn(&mut self, func: &HirFn, args: Vec<CVal>, this_obj: Option<ObjId>) -> CVal {
        self.exec_fn_with_throw(func, args, this_obj).0
    }

    fn exec_fn_with_throw(
        &mut self,
        func: &HirFn,
        args: Vec<CVal>,
        this_obj: Option<ObjId>,
    ) -> (CVal, bool) {
        if self.call_depth >= MAX_CALL_DEPTH || !self.tick() {
            return (CVal::unknown(), false);
        }
        self.call_depth += 1;
        let mut frame = HashMap::new();
        let mut types = HashMap::new();

        let effective_this = this_obj.or_else(|| {
            func.class_name
                .as_ref()
                .and_then(|c| self.alloc_obj(Some(c.clone())))
        });

        for (idx, param) in func.params.iter().enumerate() {
            if let Some(nt) = param
                .ty
                .as_deref()
                .and_then(|s| NumType::parse(s, self.index.lang))
            {
                types.insert(param.name.clone(), nt);
            }
            let val = if let Some(a) = args.get(idx) {
                a.clone()
            } else if let Some(def) = &param.default {
                self.eval_expr(def)
            } else {
                CVal::unknown()
            };
            frame.insert(param.name.clone(), val);
        }

        self.frames.push(frame);
        self.var_types.push(types);
        self.this_stack.push(effective_this);
        let prev_assigned = std::mem::take(&mut self.assigned_in_current_fn);
        collect_assigned_and_macro_args(&func.body, &mut self.assigned_in_current_fn);

        let (ret, threw) = match self.exec_stmts(&func.body) {
            Flow::Return(v) => (v, false),
            Flow::Throw => (CVal::unknown(), true),
            _ => (CVal::unknown(), false),
        };

        self.assigned_in_current_fn = prev_assigned;
        self.frames.pop();
        self.var_types.pop();
        self.this_stack.pop();
        self.call_depth -= 1;
        (ret, threw)
    }

    fn exec_stmts(&mut self, stmts: &[HirStmt]) -> Flow {
        for stmt in stmts {
            if !self.tick() {
                return Flow::BudgetExhausted;
            }
            let flow = self.exec_stmt(stmt);
            if !matches!(flow, Flow::Normal) {
                return flow;
            }
        }
        Flow::Normal
    }

    fn exec_stmt(&mut self, stmt: &HirStmt) -> Flow {
        if !self.tick() {
            return Flow::BudgetExhausted;
        }
        match stmt {
            HirStmt::VarDecl {
                target,
                ty,
                init,
                span,
                ..
            } => {
                let parsed_ty = ty
                    .as_deref()
                    .and_then(|s| NumType::parse(s, self.index.lang));
                let declared_array_cap = ty
                    .as_deref()
                    .and_then(|t| parse_stack_array_decl(t, self.index));
                let val = if let Some(expr) = init {
                    let v = self.eval_expr(expr);
                    // C/C++ aggregate initializer `int buf[10] = { 0 };`: declared array size
                    // overrides the shorter initializer list length (C99 §6.7.9).
                    if let (Some(decl_cap), Concrete::Ptr { region, .. }) =
                        (declared_array_cap, &v.concrete)
                    {
                        if let Some(reg) = self.regions.get_mut(region.0 as usize) {
                            if decl_cap > reg.cap {
                                reg.cap = decl_cap;
                            }
                            reg.init = InitState::Initialized;
                        }
                        v
                    } else if let Some(nt) = parsed_ty {
                        self.coerce_and_check_narrowing(v, nt, *span)
                    } else {
                        v
                    }
                } else if let Some(array_cap) = declared_array_cap {
                    let elem_bytes = ty
                        .as_deref()
                        .map(|t| elem_bytes_from_type(t, self.index.lang))
                        .unwrap_or(1);
                    if let Some(rid) = self.alloc_region(
                        AllocKind::Stack,
                        array_cap,
                        elem_bytes,
                        InitState::Uninitialized,
                        *span,
                    ) {
                        CVal::ptr(rid, 0)
                    } else {
                        CVal::unknown()
                    }
                } else if ty.as_deref().is_some_and(|t| t.contains('[')) {
                    // C/C++ stack array with complex size expression (e.g. `BYTE buf[(100-1)*sizeof(wchar_t)]`):
                    // allocate a Stack region with unknown capacity `-1` so array-to-pointer decay never
                    // triggers false CWE-457 uninitialized-scalar warnings.
                    let elem_bytes = ty
                        .as_deref()
                        .map(|t| elem_bytes_from_type(t, self.index.lang))
                        .unwrap_or(1);
                    if let Some(rid) = self.alloc_region(
                        AllocKind::Stack,
                        -1,
                        elem_bytes,
                        InitState::Uninitialized,
                        *span,
                    ) {
                        CVal::ptr(rid, 0)
                    } else {
                        CVal::unknown()
                    }
                } else if matches!(self.index.lang, "c" | "cpp")
                    && (parsed_ty.is_some() || ty.as_deref().is_some_and(|t| t.contains('*')))
                {
                    // ISO C / C++: only primitive scalars and raw pointers are uninitialized
                    // by default; C++ class types invoke their default constructor!
                    CVal::uninit()
                } else {
                    // Non-C/C++ declarations without an explicit `= null` initializer (e.g.
                    // Go value structs `var req Payload;`, Java/C# locals checked by javac/csc)
                    // start `Unknown` so Go zero-value structs never fire false NULL derefs!
                    CVal::unknown()
                };

                if let (HirTarget::Ident(name), Some(nt)) = (target, parsed_ty) {
                    self.set_var_type(name.clone(), nt);
                }
                self.bind_target(target, val, *span);
                Flow::Normal
            }

            HirStmt::Assign {
                target,
                op,
                value,
                span,
            } => {
                let rhs = self.eval_expr(value);
                self.exec_assign(target, *op, rhs, *span);
                Flow::Normal
            }

            HirStmt::Expr { expr, .. } => {
                let _ = self.eval_expr(expr);
                Flow::Normal
            }

            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let take_then = self.eval_branch_condition(cond);
                if take_then {
                    self.exec_stmts(then_body)
                } else {
                    let flow = self.exec_stmts(else_body);
                    // Soundness guard against placeholder-null FPs: if the untaken `then_body`
                    // allocated a variable `v` that was only initialized to a `null` placeholder
                    // before the `if` (e.g. `int[] arr = null; if (n > 0) arr = new int[n]; else log("err");`)
                    // and `else_body` did not explicitly assign `null`, promote `v` to `Unknown`
                    // unless `cond` itself is an explicit null-check on `v`.
                    if matches!(flow, Flow::Normal) {
                        let mut then_assigned = HashSet::new();
                        collect_assigned_names(then_body, &mut then_assigned);
                        let mut else_assigned = HashSet::new();
                        collect_assigned_names(else_body, &mut else_assigned);
                        let cond_key = canonical_expr_key(cond);
                        for vname in then_assigned {
                            if !else_assigned.contains(&vname)
                                && !cond_key.contains(&vname)
                                && self
                                    .get_var(&vname)
                                    .is_some_and(|v| matches!(v.concrete, Concrete::Null))
                            {
                                self.assign_var(&vname, CVal::unknown());
                            }
                        }
                    }
                    flow
                }
            }

            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => {
                // Handle single-element wrapped scrutinee (e.g. C# `switch (6)` lowered via arguments)
                let scr = match scrutinee {
                    HirExpr::List { elements, .. } if elements.len() == 1 => {
                        self.eval_expr(&elements[0])
                    }
                    other => self.eval_expr(other),
                };
                let mut matched = false;
                let mut falling = false;
                for arm in arms {
                    if !falling {
                        for pat in &arm.patterns {
                            let pv = self.eval_expr(pat);
                            if values_equal(&scr, &pv) == Some(true) {
                                matched = true;
                                falling = true;
                                break;
                            }
                        }
                    }
                    if falling {
                        match self.exec_stmts(&arm.body) {
                            Flow::Break => return Flow::Normal,
                            Flow::Normal => {
                                if !arm.falls_through {
                                    return Flow::Normal;
                                }
                            }
                            other => return other,
                        }
                    }
                }
                if !matched {
                    match self.exec_stmts(default) {
                        Flow::Break | Flow::Normal => {}
                        other => return other,
                    }
                }
                Flow::Normal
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
            } => self.exec_loop(
                init.as_deref(),
                cond.as_ref(),
                update.as_deref(),
                iter_var.as_ref(),
                iter_expr.as_ref(),
                body,
                *is_do_while,
                *span,
            ),

            HirStmt::Try {
                body,
                catches: _,
                finally,
                ..
            } => {
                let f = self.exec_stmts(body);
                let _ = self.exec_stmts(finally);
                match f {
                    Flow::Throw => Flow::Normal,
                    other => other,
                }
            }

            HirStmt::Return { value, .. } => {
                let v = value
                    .as_ref()
                    .map(|e| self.eval_expr(e))
                    .unwrap_or_else(CVal::null);
                Flow::Return(v)
            }

            HirStmt::Throw { .. } => Flow::Throw,
            HirStmt::Break { .. } => Flow::Break,
            HirStmt::Continue { .. } => Flow::Continue,
            HirStmt::Block { stmts, .. } => self.exec_stmts(stmts),
            HirStmt::LocalFn(_) => Flow::Normal,
        }
    }

    /// Executes `for`, `while`, `do-while`, and `for-each` loops with **Induction Boundary Jumping**
    /// so million-iteration loops finish in microseconds while witnessing exact OOB / CWE-400 faults!
    #[allow(clippy::too_many_arguments)]
    fn exec_loop(
        &mut self,
        init: Option<&HirStmt>,
        cond: Option<&HirExpr>,
        update: Option<&HirStmt>,
        iter_var: Option<&HirTarget>,
        iter_expr: Option<&HirExpr>,
        body: &[HirStmt],
        is_do_while: bool,
        span: Span,
    ) -> Flow {
        if let Some(init_stmt) = init {
            let f = self.exec_stmt(init_stmt);
            if !matches!(f, Flow::Normal) {
                return f;
            }
        }

        // For-each loop over a list/array/object
        if let (Some(ivar), Some(iexpr)) = (iter_var, iter_expr) {
            let coll = self.eval_expr(iexpr);
            let items: Vec<CVal> = match &coll.concrete {
                Concrete::Obj(oid) => self
                    .objects
                    .get(oid.0 as usize)
                    .map(|o| {
                        if !o.list_elems.is_empty() {
                            o.list_elems.clone()
                        } else {
                            o.map_entries.values().cloned().collect()
                        }
                    })
                    .unwrap_or_default(),
                Concrete::Ptr { region, .. } => self
                    .regions
                    .get(region.0 as usize)
                    .map(|r| r.elems.values().cloned().collect())
                    .unwrap_or_default(),
                _ => {
                    if coll.tainted {
                        vec![coll]
                    } else {
                        Vec::new()
                    }
                }
            };
            for item in items.into_iter().take(MAX_LOOP_CONCRETE_ITERS) {
                self.bind_target(ivar, item, span);
                match self.exec_stmts(body) {
                    Flow::Break => break,
                    Flow::Continue | Flow::Normal => {}
                    other => return other,
                }
            }
            return Flow::Normal;
        }

        // Check for symbolic unbounded loop upper bound (`for (i = 0; i < count; i++)` where `count` is symbolic > 10_000)
        let induction_info = cond.and_then(|c| self.extract_loop_bound(c));
        if let Some((ref idx_var, bound_val, bound_is_sym, inclusive)) = induction_info {
            let effective_iters = if inclusive { bound_val + 1 } else { bound_val };
            if bound_is_sym && effective_iters > MAX_UNBOUNDED_LOOP {
                self.record_fault(
                    39,
                    span,
                    format!(
                        "loop bound `{idx_var} {} {bound_val}` is externally controlled (world `{}`)",
                        if inclusive { "<=" } else { "<" },
                        self.plan.probe_label
                    ),
                    format!(
                        "Uncontrolled loop iteration count proven by Maple-MVM (`{idx_var}` up to `{bound_val}`)"
                    ),
                );
            }
        }

        let mut iter = 0usize;
        loop {
            if !self.tick() {
                return Flow::BudgetExhausted;
            }
            if (!is_do_while || iter > 0)
                && let Some(c) = cond
            {
                let enter = if iter == 0 && self.eval_expr(c).is_unknown() {
                    true
                } else if iter > 0 && induction_info.is_none() && self.eval_expr(c).is_unknown() {
                    false
                } else {
                    self.eval_branch_condition(c)
                };
                if !enter {
                    break;
                }
            }

            match self.exec_stmts(body) {
                Flow::Break => break,
                Flow::Continue | Flow::Normal => {}
                other => return other,
            }

            if let Some(upd) = update {
                let f = self.exec_stmt(upd);
                if !matches!(f, Flow::Normal) {
                    return f;
                }
            }

            iter += 1;
            if iter >= MAX_LOOP_CONCRETE_ITERS {
                // Induction Boundary Jump: jump straight to the critical upper boundary iteration!
                if let Some((ref idx_var, bound_val, _, inclusive)) = induction_info {
                    let last_idx = if inclusive { bound_val } else { bound_val - 1 };
                    if last_idx >= iter as i128 {
                        let ty = self.get_var_type(idx_var).unwrap_or(NumType::I32);
                        // Also probe any live region capacity strictly smaller than `last_idx`
                        let mut jump_target = last_idx;
                        for reg in &self.regions {
                            if reg.alive && reg.cap > 0 && reg.cap <= last_idx {
                                jump_target = reg.cap;
                                break;
                            }
                        }
                        self.assign_var(idx_var, CVal::int_val(jump_target, ty));
                        let _ = self.exec_stmts(body);
                    }
                }
                break;
            }
        }
        Flow::Normal
    }

    /// Extracts `(idx_var, upper_bound_val, is_symbolic, inclusive)` from standard loop conditions
    /// like `i < n`, `i <= n`, `i < destLen`.
    fn extract_loop_bound(&mut self, cond: &HirExpr) -> Option<(String, i128, bool, bool)> {
        let HirExpr::Binary {
            op, left, right, ..
        } = cond
        else {
            return None;
        };
        let inclusive = match op {
            BinOp::Lt => false,
            BinOp::Le => true,
            _ => return None,
        };
        let HirExpr::Ident { name, .. } = left.as_ref() else {
            return None;
        };
        let rv = self.eval_expr(right);
        let (bval, _) = rv.as_int()?;
        Some((name.clone(), bval, rv.is_symbolic(), inclusive))
    }

    /// Evaluates an `if` / loop branch condition and records symbolic flip candidates.
    /// Evaluates an `if` / loop branch condition and records symbolic flip candidates.
    ///
    /// Normalizes complementary binary predicates (`!=` vs `==`, `>=` vs `<`, `>` vs `<=`)
    /// so an unknown predicate can never evaluate to both `x == 5` and `x != 5` being true
    /// within the same concolic world.
    fn eval_branch_condition(&mut self, cond: &HirExpr) -> bool {
        // Handle negated unknown predicate `!flag` consistently with `flag`!
        if let HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } = cond
        {
            return !self.eval_branch_condition(operand);
        }

        // Check if this is a comparison on a symbolic numeric input (record flip candidate)
        // or an unknown comparison needing logical complement normalization.
        if let HirExpr::Binary {
            op,
            left,
            right,
            span,
        } = cond
            && matches!(
                op,
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
            )
        {
            let lv = self.eval_expr(left);
            let rv = self.eval_expr(right);
            if let (Provenance::Symbolic { sym_id, .. }, Some((lval, lty)), Some((rval, _))) =
                (&lv.prov, lv.as_int(), rv.as_int())
            {
                let res = eval_int_cmp(*op, lval, rval);
                let flip_val = compute_flip_value(*op, rval, res);
                self.observed_branches.push(ObservedBranch::NumericCmp {
                    sym_id: sym_id.0,
                    ty: lty,
                    flip_value: flip_val,
                });
                return res;
            }
            if matches!(op, BinOp::Eq | BinOp::Ne) {
                // Record string-equality branch flip targets (e.g. `if ($mode === 'debug')`)
                // so concolic execution can synthesize multi-input witnesses (`sym1 = 'debug'`, `sym2 = attack`).
                if let (
                    Provenance::Symbolic { sym_id, .. },
                    Concrete::Str(lstr),
                    Concrete::Str(rstr),
                ) = (&lv.prov, &lv.concrete, &rv.concrete)
                    && !rv.is_symbolic()
                    && !rstr.is_empty()
                    && rstr.len() <= 64
                    && lstr != rstr
                {
                    self.observed_branches.push(ObservedBranch::StringEq {
                        sym_id: sym_id.0,
                        target: rstr.clone(),
                    });
                } else if let (
                    Concrete::Str(lstr),
                    Provenance::Symbolic { sym_id, .. },
                    Concrete::Str(rstr),
                ) = (&lv.concrete, &rv.prov, &rv.concrete)
                    && !lv.is_symbolic()
                    && !lstr.is_empty()
                    && lstr.len() <= 64
                    && lstr != rstr
                {
                    self.observed_branches.push(ObservedBranch::StringEq {
                        sym_id: sym_id.0,
                        target: lstr.clone(),
                    });
                }
            }
            if let Some(b) = eval_binary_bool(*op, &lv, &rv) {
                return b;
            }
            let (norm_op, invert) = match op {
                BinOp::Ne => (BinOp::Eq, true),
                BinOp::Ge => (BinOp::Lt, true),
                BinOp::Gt => (BinOp::Le, true),
                other => (*other, false),
            };
            let norm_expr = HirExpr::Binary {
                op: norm_op,
                left: left.clone(),
                right: right.clone(),
                span: *span,
            };
            let key = canonical_expr_key(&norm_expr);
            let base_truth = if let Some(&cached) = self.branch_cache.get(&key) {
                cached
            } else {
                let chosen = self.plan.default_unknown_branch;
                self.branch_cache.insert(key.clone(), chosen);
                self.observed_branches.push(ObservedBranch::UnknownPred {
                    expr_key: key,
                    taken: chosen,
                });
                chosen
            };
            return if invert { !base_truth } else { base_truth };
        }

        let val = self.eval_expr(cond);
        if let Some(b) = val.as_bool() {
            return b;
        }

        // Unknown symbolic predicate (e.g. `if (globalTrue)` or `if (external_check())`):
        // assign a CONSISTENT truth value for this canonical expression within the world!
        let key = canonical_expr_key(cond);
        if let Some(&cached) = self.branch_cache.get(&key) {
            return cached;
        }
        let chosen = self.plan.default_unknown_branch;
        self.branch_cache.insert(key.clone(), chosen);
        self.observed_branches.push(ObservedBranch::UnknownPred {
            expr_key: key,
            taken: chosen,
        });
        chosen
    }

    fn bind_target(&mut self, target: &HirTarget, val: CVal, span: Span) {
        match target {
            HirTarget::Ident(name) => self.set_local(name.clone(), val),
            HirTarget::Field { base, field } => {
                let bv = self.eval_expr(base);
                if let Concrete::Obj(oid) = bv.concrete {
                    if let Some(obj) = self.objects.get_mut(oid.0 as usize) {
                        if val.tainted {
                            obj.tainted_any = true;
                        }
                        obj.fields.insert(field.clone(), val);
                    }
                } else if let Concrete::Ptr { region, .. } = bv.concrete {
                    self.check_region_access(region, 0, true, span);
                }
            }
            HirTarget::Index { base, index } => {
                let bv = self.eval_expr(base);
                let iv = self.eval_expr(index);
                self.write_index(&bv, &iv, val, span);
            }
            HirTarget::Destructure(targets) => {
                for t in targets {
                    self.bind_target(t, val.clone(), span);
                }
            }
            HirTarget::Wildcard => {}
        }
    }

    fn exec_assign(&mut self, target: &HirTarget, op: AssignOp, rhs: CVal, span: Span) {
        match target {
            HirTarget::Ident(name) => {
                // In `ironoak-hir`, `*ptr = scalar` lowers `HirExpr::Deref(ptr)` to
                // `HirTarget::Ident("ptr")`. When the existing binding is a `Concrete::Ptr`
                // and `rhs` is a scalar (not `Null`/`Ptr`), this is a dereference write
                // through the pointer rather than rebinding the pointer variable itself!
                if op == AssignOp::Assign
                    && matches!(
                        rhs.concrete,
                        Concrete::Int { .. } | Concrete::Float { .. } | Concrete::Bool(_)
                    )
                    && let Some(cur) = self.get_var(name)
                {
                    match cur.concrete {
                        Concrete::Ptr { region, offset } => {
                            self.check_region_access(region, offset, true, span);
                            if let Some(reg) = self.regions.get_mut(region.0 as usize) {
                                reg.init = InitState::Initialized;
                                if (0..64).contains(&offset) {
                                    reg.elems.insert(offset, rhs);
                                }
                            }
                            return;
                        }
                        Concrete::VarRef {
                            frame_depth,
                            name: target_var,
                        } => {
                            let coerced = if let Some(nt) = self.get_var_type(&target_var) {
                                self.coerce_and_check_narrowing(rhs, nt, span)
                            } else {
                                rhs
                            };
                            if let Some(f) = self.frames.get_mut(frame_depth) {
                                f.insert(target_var, coerced);
                            }
                            return;
                        }
                        _ => {}
                    }
                }
                let final_val = if op == AssignOp::Assign {
                    if let Some(nt) = self.get_var_type(name) {
                        self.coerce_and_check_narrowing(rhs, nt, span)
                    } else {
                        rhs
                    }
                } else {
                    let cur = self.get_var(name).unwrap_or_else(CVal::unknown);
                    let bin = match op {
                        AssignOp::AddAssign => BinOp::Add,
                        AssignOp::SubAssign => BinOp::Sub,
                        AssignOp::MulAssign => BinOp::Mul,
                        AssignOp::DivAssign => BinOp::Div,
                        AssignOp::ModAssign => BinOp::Mod,
                        AssignOp::ConcatAssign => BinOp::Concat,
                        AssignOp::BitOrAssign => BinOp::BitOr,
                        AssignOp::BitAndAssign => BinOp::BitAnd,
                        AssignOp::NullCoalesceAssign => BinOp::NullCoalesce,
                        AssignOp::Assign => unreachable!(),
                    };
                    let res = self.eval_binary_vals(bin, cur, rhs, span);
                    if let Some(nt) = self.get_var_type(name) {
                        self.coerce_and_check_narrowing(res, nt, span)
                    } else {
                        res
                    }
                };
                self.assign_var(name, final_val);
            }
            HirTarget::Field { base, field } => {
                // In C/C++, writing to a struct-array element field (`data[i].intOne = i`)
                // is a WRITE to `data[i]` (initializing the region & checking OOB write),
                // NEVER an uninitialized read of `data[i]`!
                if let HirExpr::Index {
                    base: arr_expr,
                    index: idx_expr,
                    ..
                } = base.as_ref()
                {
                    let arr_v = self.eval_expr(arr_expr);
                    let idx_v = self.eval_expr(idx_expr);
                    if let (Concrete::Ptr { region, offset }, Some((i, _))) =
                        (arr_v.concrete, idx_v.as_int())
                    {
                        let eff = offset.saturating_add(i);
                        self.check_region_access(region, eff, true, span);
                        if let Some(reg) = self.regions.get_mut(region.0 as usize) {
                            reg.init = InitState::Initialized;
                        }
                        return;
                    }
                }
                // In C/C++, writing to a field of a local struct/union (`service.sin_family = ...`,
                // `myUnion.unionFirst = data`) initializes the struct/union rather than reading an
                // uninitialized scalar!
                if let HirExpr::Ident { name, .. } = base.as_ref()
                    && self
                        .get_var(name)
                        .is_none_or(|v| matches!(v.concrete, Concrete::Uninit | Concrete::Unknown))
                    && let Some(oid) = self.alloc_obj(None)
                {
                    self.assign_var(name, CVal::obj(oid));
                }
                let bv = self.eval_expr(base);
                // Check SQL/header property sinks like `cmd.CommandText = sql`
                if field.eq_ignore_ascii_case("CommandText") {
                    self.observe_sink(SinkGrammar::Sql, &rhs, span);
                }
                if let Concrete::Obj(oid) = bv.concrete {
                    if let Some(obj) = self.objects.get_mut(oid.0 as usize) {
                        if rhs.tainted {
                            obj.tainted_any = true;
                        }
                        obj.fields.insert(field.clone(), rhs);
                    }
                } else if let Concrete::Ptr { region, offset } = bv.concrete {
                    self.check_region_access(region, offset, true, span);
                    if let Some(reg) = self.regions.get_mut(region.0 as usize) {
                        reg.init = InitState::Initialized;
                    }
                } else if matches!(bv.concrete, Concrete::Null) {
                    self.record_fault(
                        22,
                        span,
                        format!(
                            "null pointer field write `.{field}` (world `{}`)",
                            self.plan.probe_label
                        ),
                        format!("NULL pointer dereference on `.{field}` proven by Maple-MVM"),
                    );
                }
            }
            HirTarget::Index { base, index } => {
                let bv = self.eval_expr(base);
                let iv = self.eval_expr(index);
                self.write_index(&bv, &iv, rhs, span);
            }
            HirTarget::Destructure(items) => {
                for t in items {
                    self.exec_assign(t, op, rhs.clone(), span);
                }
            }
            HirTarget::Wildcard => {}
        }
    }

    fn write_index(&mut self, base: &CVal, index: &CVal, val: CVal, span: Span) {
        match &base.concrete {
            Concrete::Null => {
                self.record_fault(
                    22,
                    span,
                    format!(
                        "indexed write into NULL pointer/array (world `{}`)",
                        self.plan.probe_label
                    ),
                    "NULL pointer/array dereference on indexed write proven by Maple-MVM"
                        .to_string(),
                );
            }
            Concrete::Ptr { region, offset } => {
                if let Some((idx, _)) = index.as_int() {
                    let eff = offset.saturating_add(idx);
                    self.check_region_access(*region, eff, true, span);
                    if let Some(reg) = self.regions.get_mut(region.0 as usize) {
                        reg.init = InitState::Initialized;
                        if val.tainted {
                            reg.tainted_contents = true;
                        }
                        if (0..64).contains(&eff) {
                            reg.elems.insert(eff, val);
                        }
                    }
                }
            }
            Concrete::Obj(oid) => {
                if let Some(obj) = self.objects.get_mut(oid.0 as usize) {
                    if val.tainted {
                        obj.tainted_any = true;
                    }
                    if let Some(k) = index.as_str() {
                        if k.is_empty() {
                            obj.list_elems.push(val);
                        } else {
                            obj.map_entries.insert(k.to_string(), val);
                        }
                    } else if let Some((i, _)) = index.as_int() {
                        if i >= 0 && (i as usize) < 128 {
                            let idx = i as usize;
                            if idx >= obj.list_elems.len() {
                                obj.list_elems.resize(idx + 1, CVal::null());
                            }
                            obj.list_elems[idx] = val;
                        }
                    } else if matches!(index.concrete, Concrete::Null | Concrete::Unknown) {
                        // PHP `$arr[] = val` empty-bracket append
                        obj.list_elems.push(val);
                    }
                }
            }
            _ => {}
        }
    }

    fn read_index(&mut self, base: &CVal, index: &CVal, span: Span) -> CVal {
        match &base.concrete {
            Concrete::Null => {
                self.record_fault(
                    22,
                    span,
                    format!(
                        "indexed read from NULL pointer/array (world `{}`)",
                        self.plan.probe_label
                    ),
                    "NULL pointer/array dereference on indexed read proven by Maple-MVM"
                        .to_string(),
                );
                CVal::unknown()
            }
            Concrete::Ptr { region, offset } => {
                if let Some((idx, _)) = index.as_int() {
                    let eff = offset.saturating_add(idx);
                    self.check_region_access(*region, eff, false, span);
                    if let Some(reg) = self.regions.get(region.0 as usize).cloned() {
                        if reg.init == InitState::Uninitialized && !reg.elems.contains_key(&eff) {
                            self.record_fault(
                                38,
                                span,
                                format!(
                                    "read from uninitialized {} buffer at index `{eff}` (world `{}`)",
                                    reg.kind.label(),
                                    self.plan.probe_label
                                ),
                                format!(
                                    "Use of uninitialized {} buffer at index `{eff}` proven by Maple-MVM",
                                    reg.kind.label()
                                ),
                            );
                        }
                        if let Some(elem) = reg.elems.get(&eff) {
                            return elem.clone();
                        }
                        if reg.tainted_contents {
                            return self.fresh_sym_str("region-read");
                        }
                    }
                }
                CVal::unknown()
            }
            Concrete::Obj(oid) => {
                if let Some(obj) = self.objects.get(oid.0 as usize).cloned() {
                    if let Some(k) = index.as_str() {
                        if let Some(v) = obj.map_entries.get(k) {
                            return v.clone();
                        }
                    } else if let Some((i, _)) = index.as_int()
                        && i >= 0
                        && let Some(v) = obj.list_elems.get(i as usize)
                    {
                        return v.clone();
                    }
                    if obj.tainted_any {
                        return self.fresh_sym_str("container-read");
                    }
                }
                CVal::unknown()
            }
            Concrete::Str(s) => {
                // Character indexing into a string (enables custom loop sanitizers!)
                if let Some((i, _)) = index.as_int()
                    && i >= 0
                    && let Some(ch) = s.as_bytes().get(i as usize)
                {
                    let mut cv = CVal::str_val((*ch as char).to_string());
                    cv.tainted = base.tainted;
                    return cv;
                }
                // Keyed lookup into a symbolic source container (e.g. Python `request.args["id"]`)
                if base.tainted
                    && let Some(k) = index.as_str()
                {
                    let label = match &base.prov {
                        Provenance::Symbolic { label, .. } => format!("{label}[{k}]"),
                        _ => format!("source[{k}]"),
                    };
                    return self.fresh_sym_str(&label);
                }
                CVal::unknown()
            }
            _ => {
                if base.tainted {
                    self.fresh_sym_str("source-index")
                } else {
                    CVal::unknown()
                }
            }
        }
    }

    /// Checks a memory region access `(region, eff_index)` for UAF (`23`), OOB write (`26`),
    /// or OOB read / under-read (`27`).
    fn check_region_access(
        &mut self,
        region: RegionId,
        eff_index: i128,
        is_write: bool,
        span: Span,
    ) {
        let Some(reg) = self.regions.get(region.0 as usize).cloned() else {
            return;
        };
        if !reg.alive {
            self.record_fault(
                23,
                span,
                format!(
                    "dereference of freed {} region at offset `{eff_index}` (world `{}`)",
                    reg.kind.label(),
                    self.plan.probe_label
                ),
                format!(
                    "Use-After-Free on {} allocation at offset `{eff_index}` proven by Maple-MVM",
                    reg.kind.label()
                ),
            );
            return;
        }
        if reg.cap >= 0 && (eff_index < 0 || eff_index >= reg.cap) {
            let rule_id = if is_write { 26 } else { 27 };
            let op = if is_write { "write" } else { "read" };
            let kind_str = if eff_index < 0 {
                "underflow"
            } else {
                "overflow"
            };
            self.record_fault(
                rule_id,
                span,
                format!(
                    "buffer {op} {kind_str}: index `{eff_index}` outside `[0, {})` on {} allocation (world `{}`)",
                    reg.cap,
                    reg.kind.label(),
                    self.plan.probe_label
                ),
                format!(
                    "Out-of-bounds {op} ({kind_str}) at index `{eff_index}` on capacity `{}` proven by Maple-MVM",
                    reg.cap
                ),
            );
        }
    }

    fn eval_expr(&mut self, expr: &HirExpr) -> CVal {
        if self.expr_depth >= MAX_EXPR_DEPTH || !self.tick() {
            return CVal::unknown();
        }
        self.expr_depth += 1;
        let res = self.eval_expr_inner(expr);
        self.expr_depth -= 1;
        res
    }

    fn eval_expr_inner(&mut self, expr: &HirExpr) -> CVal {
        match expr {
            HirExpr::Lit { value, .. } => eval_literal_simple(value).unwrap_or_else(CVal::unknown),

            HirExpr::Ident { name, span } => {
                let resolved = self.index.resolve_define(name);
                if resolved != name
                    && let Ok(n) = resolved.parse::<i128>()
                {
                    return CVal::int_val(n, NumType::I32);
                }
                if is_source_ident_or_base(self.index.lang, resolved) {
                    return self.fresh_sym_str(resolved);
                }
                if let Some(v) = self.get_var(resolved) {
                    if matches!(v.concrete, Concrete::Uninit) {
                        // Only emit definite CWE-457 scalar uninit fault when `resolved` is
                        // never assigned on any branch/loop-comma-init in this function;
                        // uninitialized `alloca`/`malloc` buffer reads are checked separately
                        // in `read_index` and `Deref` with full region precision.
                        if !self.assigned_in_current_fn.contains(resolved) {
                            self.record_fault(
                                38,
                                *span,
                                format!(
                                    "read of uninitialized local `{name}` (world `{}`)",
                                    self.plan.probe_label
                                ),
                                format!(
                                    "Use of uninitialized variable `{name}` proven by Maple-MVM"
                                ),
                            );
                        }
                        return CVal::unknown();
                    }
                    return v;
                }
                if let Some(&iv) = self.plan.int_name_overrides.get(resolved) {
                    let ty = self.get_var_type(resolved).unwrap_or(NumType::I32);
                    return CVal::int_val(iv, ty);
                }
                if let Some(sv) = self.plan.str_name_overrides.get(resolved).cloned() {
                    return CVal::str_val(sv);
                }
                let low = resolved.to_ascii_lowercase();
                if self.index.top_fns.contains_key(&low) {
                    return CVal {
                        concrete: Concrete::FnRef(low),
                        prov: Provenance::Concrete,
                        sym_bounds: None,
                        tainted: false,
                    };
                }
                CVal::unknown()
            }

            HirExpr::Field {
                base,
                field,
                optional,
                span,
            } => {
                // Check qualified static constants like `Integer.MAX_VALUE`, `int.MaxValue`, `IO.staticTrue`
                if let HirExpr::Ident { name: bname, .. } = base.as_ref() {
                    if let Some(cv) = eval_well_known_static_field(bname, field) {
                        return cv;
                    }
                    let qualified = format!("{bname}.{field}");
                    if let Some(v) = self.get_var(&qualified) {
                        return v;
                    }
                    if is_source_ident_or_base(self.index.lang, &qualified)
                        || is_source_field(bname, field)
                    {
                        return self.fresh_sym_str(&qualified);
                    }
                }
                let bv = self.eval_expr(base);
                match &bv.concrete {
                    Concrete::Null if !optional => {
                        self.record_fault(
                            22,
                            *span,
                            format!(
                                "NULL dereference reading `.{field}` (world `{}`)",
                                self.plan.probe_label
                            ),
                            format!("NULL pointer dereference on `.{field}` proven by Maple-MVM"),
                        );
                        CVal::unknown()
                    }
                    Concrete::Ptr { region, offset } => {
                        if matches!(field.as_str(), "length" | "Length" | "len" | "size")
                            && let Some(reg) = self.regions.get(region.0 as usize)
                        {
                            return CVal::int_val(reg.cap, NumType::I32);
                        }
                        self.check_region_access(*region, *offset, false, *span);
                        CVal::unknown()
                    }
                    Concrete::Obj(oid) => {
                        if matches!(field.as_str(), "length" | "Length" | "Count" | "size")
                            && let Some(obj) = self.objects.get(oid.0 as usize)
                        {
                            return CVal::int_val(obj.list_elems.len() as i128, NumType::I32);
                        }
                        if let Some(obj) = self.objects.get(oid.0 as usize) {
                            if let Some(v) = obj.fields.get(field) {
                                return v.clone();
                            }
                            if obj.tainted_any {
                                return self.fresh_sym_str(field);
                            }
                        }
                        CVal::unknown()
                    }
                    Concrete::Str(s) => {
                        if matches!(field.as_str(), "length" | "Length" | "len") {
                            return CVal::int_val(s.len() as i128, NumType::I32);
                        }
                        if bv.tainted {
                            let label = match &bv.prov {
                                Provenance::Symbolic { label, .. } => format!("{label}.{field}"),
                                _ => field.clone(),
                            };
                            return self.fresh_sym_str(&label);
                        }
                        CVal::unknown()
                    }
                    _ => {
                        if bv.tainted || is_source_field("", field) {
                            self.fresh_sym_str(field)
                        } else {
                            CVal::unknown()
                        }
                    }
                }
            }

            HirExpr::Index {
                base, index, span, ..
            } => {
                // Direct superglobal / HTTP parameter indexing: `$_GET['id']`, `req.query['id']`, `Request.QueryString["id"]`
                if let HirExpr::Ident { name, .. } = base.as_ref()
                    && is_source_ident_or_base(self.index.lang, name)
                {
                    let label = if let HirExpr::Lit {
                        value: HirLiteral::Str(k),
                        ..
                    } = index.as_ref()
                    {
                        format!("{name}[{k}]")
                    } else {
                        name.clone()
                    };
                    return self.fresh_sym_str(&label);
                }
                let bv = self.eval_expr(base);
                let iv = self.eval_expr(index);
                self.read_index(&bv, &iv, *span)
            }

            HirExpr::Unary { op, operand, span } => {
                let v = self.eval_expr(operand);
                match op {
                    UnaryOp::Neg => match v.concrete {
                        Concrete::Int { val, ty } => {
                            let neg = val.saturating_neg();
                            self.check_int_range(neg, ty, v.is_symbolic(), "unary negation", *span);
                            let mut out = CVal::int_val(neg, ty);
                            out.prov = v.prov;
                            out.tainted = v.tainted;
                            out
                        }
                        Concrete::Float { val, ty } => {
                            let mut out = CVal::float_val(-val, ty);
                            out.prov = v.prov;
                            out.tainted = v.tainted;
                            out
                        }
                        _ => CVal::unknown(),
                    },
                    UnaryOp::Not => v
                        .as_bool()
                        .map(|b| CVal::bool_val(!b))
                        .unwrap_or_else(CVal::unknown),
                    UnaryOp::BitNot => match v.concrete {
                        Concrete::Int { val, ty } => CVal::int_val(!val, ty),
                        _ => CVal::unknown(),
                    },
                    UnaryOp::Plus => v,
                }
            }

            HirExpr::Binary {
                op,
                left,
                right,
                span,
            } => {
                // Short-circuit logical `&&` and `||`
                if *op == BinOp::And {
                    let lb = self.eval_branch_condition(left);
                    if !lb {
                        return CVal::bool_val(false);
                    }
                    return CVal::bool_val(self.eval_branch_condition(right));
                }
                if *op == BinOp::Or {
                    let lb = self.eval_branch_condition(left);
                    if lb {
                        return CVal::bool_val(true);
                    }
                    return CVal::bool_val(self.eval_branch_condition(right));
                }
                let lv = self.eval_expr(left);
                let rv = self.eval_expr(right);
                self.eval_binary_vals(*op, lv, rv, *span)
            }

            HirExpr::Ternary {
                cond,
                then_expr,
                else_expr,
                ..
            } => {
                if self.eval_branch_condition(cond) {
                    self.eval_expr(then_expr)
                } else {
                    self.eval_expr(else_expr)
                }
            }

            HirExpr::Template { parts, .. } => {
                let mut out = String::new();
                let mut tainted = false;
                for part in parts {
                    match part {
                        ironoak_hir::HirTemplatePart::Literal(lit) => out.push_str(lit),
                        ironoak_hir::HirTemplatePart::Expr(e) => {
                            let v = self.eval_expr(e);
                            if v.tainted {
                                tainted = true;
                            }
                            if let Some(s) = v.to_display_string() {
                                out.push_str(&s);
                            }
                        }
                    }
                    if out.len() > MAX_STRING_LEN {
                        out.truncate(MAX_STRING_LEN);
                        break;
                    }
                }
                let mut cv = CVal::str_val(out);
                cv.tainted = tainted;
                cv
            }

            HirExpr::List { elements, span } => {
                let Some(oid) = self.alloc_obj(None) else {
                    return CVal::unknown();
                };
                let mut elems = Vec::with_capacity(elements.len().min(64));
                let mut tainted = false;
                for e in elements.iter().take(64) {
                    let v = self.eval_expr(e);
                    if v.tainted {
                        tainted = true;
                    }
                    elems.push(v);
                }
                // Also allocate a Region for fixed array literals in C/C++/Java/C#
                if matches!(self.index.lang, "c" | "cpp" | "java" | "csharp")
                    && let Some(rid) = self.alloc_region(
                        AllocKind::Stack,
                        elems.len() as i128,
                        4,
                        InitState::Initialized,
                        *span,
                    )
                {
                    if let Some(reg) = self.regions.get_mut(rid.0 as usize) {
                        reg.tainted_contents = tainted;
                        for (i, v) in elems.into_iter().enumerate() {
                            reg.elems.insert(i as i128, v);
                        }
                    }
                    return CVal::ptr(rid, 0);
                }
                if let Some(obj) = self.objects.get_mut(oid.0 as usize) {
                    obj.list_elems = elems;
                    obj.tainted_any = tainted;
                }
                CVal::obj(oid)
            }

            HirExpr::Map { entries, .. } => {
                let Some(oid) = self.alloc_obj(None) else {
                    return CVal::unknown();
                };
                let mut map = HashMap::new();
                let mut tainted = false;
                for (k, v) in entries.iter().take(64) {
                    let kv = k
                        .as_ref()
                        .and_then(|ke| self.eval_expr(ke).to_display_string())
                        .unwrap_or_default();
                    let vv = self.eval_expr(v);
                    if vv.tainted {
                        tainted = true;
                    }
                    map.insert(kv, vv);
                }
                if let Some(obj) = self.objects.get_mut(oid.0 as usize) {
                    obj.map_entries = map;
                    obj.tainted_any = tainted;
                }
                CVal::obj(oid)
            }

            HirExpr::Cast { expr, ty, span } => {
                let v = self.eval_expr(expr);
                if let Some(target_ty) = NumType::parse(ty, self.index.lang) {
                    return self.coerce_and_check_narrowing(v, target_ty, *span);
                }
                // C/C++ pointer cast `(T *)malloc(bytes)`: rescale byte region into typed element capacity!
                if ty.contains('*')
                    && let Concrete::Ptr { region, .. } = v.concrete
                {
                    let new_eb = elem_bytes_from_type(ty, self.index.lang);
                    if new_eb > 1
                        && let Some(reg) = self.regions.get_mut(region.0 as usize)
                        && reg.elem_bytes == 1
                        && reg.cap > 0
                    {
                        reg.cap /= new_eb;
                        reg.elem_bytes = new_eb;
                    }
                }
                v
            }

            HirExpr::AddressOf { expr, .. } => {
                if let HirExpr::Ident { name, .. } = expr.as_ref() {
                    let low = name.to_ascii_lowercase();
                    if self.get_var(name).is_none() && self.index.top_fns.contains_key(&low) {
                        return CVal {
                            concrete: Concrete::FnRef(low),
                            prov: Provenance::Concrete,
                            sym_bounds: None,
                            tainted: false,
                        };
                    }
                    let depth = self.frames.len().saturating_sub(1);
                    return CVal {
                        concrete: Concrete::VarRef {
                            frame_depth: depth,
                            name: name.clone(),
                        },
                        prov: Provenance::Concrete,
                        sym_bounds: None,
                        tainted: false,
                    };
                }
                if let HirExpr::Index { base, index, .. } = expr.as_ref() {
                    let bv = self.eval_expr(base);
                    let iv = self.eval_expr(index);
                    if let (Concrete::Ptr { region, offset }, Some((idx, _))) =
                        (bv.concrete, iv.as_int())
                    {
                        return CVal::ptr(region, offset.saturating_add(idx));
                    }
                }
                CVal::unknown()
            }

            HirExpr::Deref { expr, span } => {
                let v = self.eval_expr(expr);
                match v.concrete {
                    Concrete::Null => {
                        self.record_fault(
                            22,
                            *span,
                            format!(
                                "NULL pointer dereference (`*p`) (world `{}`)",
                                self.plan.probe_label
                            ),
                            "NULL pointer dereference (`*p`) proven by Maple-MVM".to_string(),
                        );
                        CVal::unknown()
                    }
                    Concrete::Ptr { region, offset } => {
                        self.check_region_access(region, offset, false, *span);
                        if let Some(reg) = self.regions.get(region.0 as usize).cloned() {
                            if reg.init == InitState::Uninitialized
                                && !reg.elems.contains_key(&offset)
                            {
                                self.record_fault(
                                    38,
                                    *span,
                                    format!(
                                        "dereference of uninitialized {} memory (world `{}`)",
                                        reg.kind.label(),
                                        self.plan.probe_label
                                    ),
                                    format!(
                                        "Use of uninitialized {} memory proven by Maple-MVM",
                                        reg.kind.label()
                                    ),
                                );
                            }
                            if let Some(elem) = reg.elems.get(&offset) {
                                return elem.clone();
                            }
                        }
                        CVal::unknown()
                    }
                    Concrete::VarRef { frame_depth, name } => self
                        .frames
                        .get(frame_depth)
                        .and_then(|f| f.get(&name).cloned())
                        .unwrap_or_else(CVal::unknown),
                    _ => CVal::unknown(),
                }
            }

            HirExpr::AssignExpr {
                target,
                op,
                value,
                span,
            } => {
                let rhs = self.eval_expr(value);
                self.exec_assign(target, *op, rhs.clone(), *span);
                rhs
            }

            HirExpr::Call {
                callee,
                args,
                is_new,
                span,
                ..
            } => self.eval_call(callee, args, *is_new, *span),

            HirExpr::Closure { .. } => CVal::unknown(),
            HirExpr::Raw { text, .. } => {
                let t = text.trim();
                if let Ok(n) = t.parse::<i128>() {
                    CVal::int_val(n, NumType::I32)
                } else if t == "true" {
                    CVal::bool_val(true)
                } else if t == "false" {
                    CVal::bool_val(false)
                } else if !t.is_empty()
                    && t.bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'$')
                {
                    self.get_var(t).unwrap_or_else(CVal::unknown)
                } else {
                    CVal::unknown()
                }
            }
        }
    }

    fn eval_binary_vals(&mut self, op: BinOp, lv: CVal, rv: CVal, span: Span) -> CVal {
        // String concatenation:
        // - `BinOp::Concat` (PHP `.`) ALWAYS concatenates strings.
        // - `BinOp::Add` concatenates strings in JS/Java/C#/Python/Go/etc., NEVER in PHP
        //   (in PHP, `+` is strictly numeric addition and coerces strings to numbers!).
        let add_is_str_concat = op == BinOp::Add
            && !matches!(self.index.lang, "php" | "php_only")
            && (matches!(lv.concrete, Concrete::Str(_)) || matches!(rv.concrete, Concrete::Str(_)));
        if op == BinOp::Concat || add_is_str_concat {
            if let (Some(ls), Some(rs)) = (lv.to_display_string(), rv.to_display_string()) {
                let mut combined = String::with_capacity((ls.len() + rs.len()).min(MAX_STRING_LEN));
                combined.push_str(&ls);
                if combined.len() < MAX_STRING_LEN {
                    let rem = MAX_STRING_LEN - combined.len();
                    if rs.len() <= rem {
                        combined.push_str(&rs);
                    } else {
                        combined.push_str(&rs[..rs.floor_char_boundary(rem)]);
                    }
                }
                let mut out = CVal::str_val(combined);
                out.tainted = lv.tainted || rv.tainted;
                if out.tainted {
                    out.prov = if matches!(lv.prov, Provenance::Symbolic { .. }) {
                        lv.prov
                    } else {
                        rv.prov
                    };
                }
                return out;
            }
            return CVal::unknown();
        }

        // In PHP, arithmetic ops (`+`, `-`, `*`, `/`, `+=`) coerce string operands to numbers!
        let (lv, rv) = if matches!(self.index.lang, "php" | "php_only")
            && matches!(
                op,
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod
            ) {
            (coerce_php_numeric(lv), coerce_php_numeric(rv))
        } else {
            (lv, rv)
        };

        // Pointer arithmetic (`ptr + k` / `ptr - k`)
        if let Concrete::Ptr { region, offset } = lv.concrete
            && let Some((delta, _)) = rv.as_int()
        {
            if op == BinOp::Add {
                return CVal::ptr(region, offset.saturating_add(delta));
            }
            if op == BinOp::Sub {
                return CVal::ptr(region, offset.saturating_sub(delta));
            }
        }

        // Membership operators (`x in coll`, `x not in coll`) across Python/JS/etc.
        if matches!(op, BinOp::In | BinOp::NotIn) {
            let found = match &rv.concrete {
                Concrete::Obj(oid) => self.objects.get(oid.0 as usize).map(|obj| {
                    if let Some(s) = lv.to_display_string() {
                        obj.map_entries.contains_key(&s)
                            || obj
                                .list_elems
                                .iter()
                                .any(|e| e.to_display_string().as_deref() == Some(s.as_str()))
                    } else {
                        false
                    }
                }),
                Concrete::Str(hay) => lv.to_display_string().map(|n| hay.contains(&n)),
                _ => None,
            };
            if let Some(b) = found {
                return CVal::bool_val(if op == BinOp::In { b } else { !b });
            }
            return CVal::unknown();
        }

        // Comparisons
        if matches!(
            op,
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
        ) {
            return eval_binary_bool(op, &lv, &rv)
                .map(CVal::bool_val)
                .unwrap_or_else(CVal::unknown);
        }

        // Floating-point arithmetic (including float div-by-zero!)
        if matches!(lv.concrete, Concrete::Float { .. })
            || matches!(rv.concrete, Concrete::Float { .. })
        {
            let lf = match lv.concrete {
                Concrete::Float { val, .. } => val,
                Concrete::Int { val, .. } => val as f64,
                _ => return CVal::unknown(),
            };
            let rf = match rv.concrete {
                Concrete::Float { val, .. } => val,
                Concrete::Int { val, .. } => val as f64,
                _ => return CVal::unknown(),
            };
            let any_sym = lv.is_symbolic() || rv.is_symbolic();
            let res = match op {
                BinOp::Add => lf + rf,
                BinOp::Sub => lf - rf,
                BinOp::Mul => lf * rf,
                BinOp::Div | BinOp::Mod => {
                    if rf == 0.0 {
                        self.record_fault(
                            28,
                            span,
                            format!(
                                "floating-point divide/mod by `0.0` (world `{}`)",
                                self.plan.probe_label
                            ),
                            "Floating-point divide/modulo by zero proven by Maple-MVM".to_string(),
                        );
                        return CVal::unknown();
                    }
                    if op == BinOp::Div { lf / rf } else { lf % rf }
                }
                _ => return CVal::unknown(),
            };
            let mut out = CVal::float_val(res, NumType::F64);
            out.tainted = any_sym;
            return out;
        }

        // Exact integer arithmetic with machine overflow / underflow / div-by-zero checks!
        let (Some((lval, lty)), Some((rval, rty))) = (lv.as_int(), rv.as_int()) else {
            return CVal::unknown();
        };
        let pty = NumType::promote_binary(lty, rty);
        let any_sym = lv.is_symbolic() || rv.is_symbolic();
        let val = match op {
            BinOp::Add => {
                let s = lval.saturating_add(rval);
                self.check_int_range(s, pty, any_sym, "addition", span);
                s
            }
            BinOp::Sub => {
                let s = lval.saturating_sub(rval);
                self.check_int_range(s, pty, any_sym, "subtraction", span);
                s
            }
            BinOp::Mul => {
                let s = lval.saturating_mul(rval);
                self.check_int_range(s, pty, any_sym, "multiplication", span);
                s
            }
            BinOp::Div | BinOp::Mod => {
                if rval == 0 {
                    self.record_fault(
                        28,
                        span,
                        format!(
                            "integer divide/modulo by `0` (world `{}`)",
                            self.plan.probe_label
                        ),
                        "Integer divide/modulo by zero proven by Maple-MVM".to_string(),
                    );
                    return CVal::unknown();
                }
                if op == BinOp::Div {
                    lval.checked_div(rval).unwrap_or(0)
                } else {
                    lval.checked_rem(rval).unwrap_or(0)
                }
            }
            BinOp::BitAnd => lval & rval,
            BinOp::BitOr => lval | rval,
            BinOp::BitXor => lval ^ rval,
            BinOp::Shl => lval.wrapping_shl((rval & 63) as u32),
            BinOp::Shr => lval.wrapping_shr((rval & 63) as u32),
            _ => return CVal::unknown(),
        };
        let mut out = CVal::int_val(val, pty);
        out.tainted = any_sym;
        if any_sym {
            out.prov = if matches!(lv.prov, Provenance::Symbolic { .. }) {
                lv.prov
            } else {
                rv.prov
            };
        }
        out
    }

    fn check_int_range(
        &mut self,
        val: i128,
        ty: NumType,
        is_symbolic: bool,
        op_name: &str,
        span: Span,
    ) {
        if ty.is_float() {
            return;
        }
        let (lo, hi) = ty.bounds();
        if val > hi {
            let kind = if is_symbolic { "symbolic" } else { "concrete" };
            self.record_fault(
                31,
                span,
                format!(
                    "{kind} {op_name} overflow: `{val} > {}::MAX ({hi})` (world `{}`)",
                    ty.label(),
                    self.plan.probe_label
                ),
                format!(
                    "Integer overflow in {op_name} (`{val}` exceeds `{}` max `{hi}`) proven by Maple-MVM",
                    ty.label()
                ),
            );
        } else if val < lo {
            let kind = if is_symbolic { "symbolic" } else { "concrete" };
            self.record_fault(
                31,
                span,
                format!(
                    "{kind} {op_name} underflow: `{val} < {}::MIN ({lo})` (world `{}`)",
                    ty.label(),
                    self.plan.probe_label
                ),
                format!(
                    "Integer underflow in {op_name} (`{val}` below `{}` min `{lo}`) proven by Maple-MVM",
                    ty.label()
                ),
            );
        }
    }

    fn coerce_and_check_narrowing(&mut self, v: CVal, target: NumType, span: Span) -> CVal {
        match v.concrete {
            Concrete::Int { val, ty } => {
                let (lo, hi) = target.bounds();
                if !target.is_float()
                    && target.byte_width() < ty.byte_width()
                    && (val < lo || val > hi)
                {
                    self.record_fault(
                            31,
                            span,
                            format!(
                                "narrowing truncation from `{}` (`{val}`) to `{}` `[{}..={}]` (world `{}`)",
                                ty.label(),
                                target.label(),
                                lo,
                                hi,
                                self.plan.probe_label
                            ),
                            format!(
                                "Numeric narrowing truncation (`{}` -> `{}` with value `{val}`) proven by Maple-MVM",
                                ty.label(),
                                target.label()
                            ),
                        );
                }
                let mut out = CVal::int_val(val.clamp(lo, hi), target);
                out.prov = v.prov;
                out.tainted = v.tainted;
                out
            }
            Concrete::Float { val, ty } => {
                if !target.is_float() {
                    let (lo, hi) = target.bounds();
                    if val < (lo as f64) || val > (hi as f64) || !val.is_finite() {
                        self.record_fault(
                            31,
                            span,
                            format!(
                                "floating-point narrowing truncation from `{}` (`{val}`) to `{}` (world `{}`)",
                                ty.label(),
                                target.label(),
                                self.plan.probe_label
                            ),
                            format!(
                                "Floating-point narrowing truncation (`{}` -> `{}`) proven by Maple-MVM",
                                ty.label(),
                                target.label()
                            ),
                        );
                    }
                    let mut out = CVal::int_val((val as i128).clamp(lo, hi), target);
                    out.prov = v.prov;
                    out.tainted = v.tainted;
                    return out;
                }
                let mut out = CVal::float_val(val, target);
                out.prov = v.prov;
                out.tainted = v.tainted;
                out
            }
            // Explicit scalar numeric cast of a string (`(int)$x`, `(float)$x`, `(double)$x`,
            // or `char c = sw.charAt(1)`): preserves `tainted` provenance so `observe_sink`
            // can prove `benign_out == attack_out` and certify the sink zero-influence safe!
            Concrete::Str(ref s) => {
                if matches!(target, NumType::U16 | NumType::I8) && s.chars().count() == 1 {
                    let code = s.chars().next().unwrap_or('\0') as i128;
                    let (lo, hi) = target.bounds();
                    let mut out = CVal::int_val(code.clamp(lo, hi), target);
                    out.tainted = v.tainted;
                    return out;
                }
                if target.is_float() {
                    let f = parse_leading_float(s);
                    let mut out = CVal::float_val(f, target);
                    out.tainted = v.tainted;
                    out
                } else {
                    let (lo, hi) = target.bounds();
                    let n = parse_leading_int(s).clamp(lo, hi);
                    let mut out = CVal::int_val(n, target);
                    out.tainted = v.tainted;
                    out
                }
            }
            _ => v,
        }
    }

    fn observe_sink(&mut self, grammar: SinkGrammar, val: &CVal, span: Span) {
        if !val.tainted {
            return;
        }
        let Some(mut text) = val.to_display_string() else {
            return;
        };
        if grammar == SinkGrammar::Html
            && let Some(lookup) = self.host_lookup
            && let Some(wrap) = lookup(span.start)
        {
            text = format!("{}{text}{}", wrap.prefix, wrap.suffix);
        }
        self.sink_obs.push(SinkObservation {
            span: (span.start, span.end),
            grammar,
            concrete_out: text,
            tainted: true,
        });
    }

    fn eval_call(&mut self, callee: &HirExpr, args: &[HirArg], is_new: bool, span: Span) -> CVal {
        let (raw_full, raw_method, recv_expr) = extract_callee_info(callee);
        let resolved_method = self.index.resolve_define(&raw_method).to_string();
        let resolved_full = if resolved_method != raw_method && !raw_full.contains('.') {
            resolved_method.clone()
        } else {
            raw_full
        };
        let mlow = resolved_method.to_ascii_lowercase();

        // 0. Compile-time `sizeof(T)` operator (ISO C / C++):
        // Only return an exact byte width for known primitive scalar types;
        // unknown user-defined structs (e.g. `sizeof(DFFFileHeader)`) return `Unknown`
        // so `sizeof(Struct) - 4` never falsely underflows!
        if mlow == "sizeof" {
            if let Some(a0) = args.first() {
                let key = canonical_expr_key(&a0.value);
                if let Some(sz) = exact_primitive_sizeof(&key, self.index.lang) {
                    return CVal::int_val(sz, NumType::U64);
                }
            }
            return CVal::unknown();
        }

        // 0b. C/C++ `va_start(args, ...)` initializes a `va_list` variable!
        if mlow == "va_start" {
            if let Some(a0) = args.first()
                && let HirExpr::Ident { name, .. } = &a0.value
            {
                self.assign_var(name, CVal::unknown());
            }
            return CVal::null();
        }

        // 1. Handle C/C++/Java/C# allocations (`new`, `new[]`, `malloc`, `calloc`, `alloca`, `ArrayList`, etc.)
        if is_new
            || matches!(
                mlow.as_str(),
                "malloc" | "calloc" | "alloca" | "_alloca" | "realloc"
            )
        {
            return self.eval_allocation(&resolved_full, &resolved_method, args, is_new, span);
        }

        // 2. Handle C/C++ deallocations (`free`, `delete`, `delete[]`)
        if matches!(mlow.as_str(), "free" | "delete" | "delete[]") {
            let mut eval_args: Vec<CVal> = args.iter().map(|a| self.eval_expr(&a.value)).collect();
            if let Some(ptr_val) = eval_args.pop() {
                self.eval_deallocation(&mlow, &ptr_val, span);
            }
            return CVal::null();
        }

        // Evaluate receiver (if any) and arguments
        let recv_val = recv_expr.map(|e| self.eval_expr(e));
        let arg_vals: Vec<CVal> = args.iter().map(|a| self.eval_expr(&a.value)).collect();

        // 3. Real regex guard / match execution (`preg_match`, `re.match`, `re.fullmatch`, `Regex.IsMatch`, `Pattern.matches`, `std::regex_match`)
        if matches!(
            mlow.as_str(),
            "preg_match" | "match" | "fullmatch" | "search" | "ismatch" | "matches" | "regex_match"
        ) && !resolved_full.to_ascii_lowercase().contains("ldap")
            && let Some(res) =
                self.eval_regex_call(&resolved_full, &mlow, recv_val.as_ref(), &arg_vals)
        {
            return res;
        }

        // 3b. Universal Math intrinsics (`abs`, `labs`, `llabs`, `fabs`, `sqrt`, `min`, `max`)
        if let Some(res) = eval_math_intrinsic(&mlow, &arg_vals) {
            return res;
        }

        // 4. Real concrete string / sanitizer / filter primitives!
        if let Some(res) = self.eval_stdlib_string_call(
            &resolved_full,
            &mlow,
            recv_val.as_ref(),
            args,
            &arg_vals,
            span,
        ) {
            return res;
        }

        // 5. Real C/C++ buffer runtime primitives (`memset`, `memcpy`, `strcpy`, `strcat`, `snprintf`, `strlen`, `wcslen`)
        if let Some(res) = self.eval_c_buffer_call(&mlow, &arg_vals, span) {
            return res;
        }

        // 6. Real numeric parsers (`atoi`, `Integer.parseInt`, `Int32.Parse`, `intval`, `floatval`, etc.)
        if let Some(target_ty) = numeric_parse_target(&resolved_full, &resolved_method) {
            // Any `&out_ptr` argument (e.g. `strtol(raw, &end, 10)`) is mutated by the callee!
            for av in arg_vals.iter().skip(1) {
                if let Concrete::VarRef {
                    frame_depth,
                    ref name,
                } = av.concrete
                    && let Some(f) = self.frames.get_mut(frame_depth)
                {
                    f.insert(name.clone(), CVal::unknown());
                }
            }
            if let Some(a0) = arg_vals.first() {
                if a0.tainted {
                    // C# `TryParse(str, out var)` writes into arg 1!
                    let sym_val = if target_ty.is_float() {
                        self.fresh_sym_float(target_ty, &resolved_full)
                    } else {
                        self.fresh_sym_int(target_ty, &resolved_full)
                    };
                    if mlow == "tryparse"
                        && let Some(arg1) = args.get(1)
                        && let HirExpr::Ident { name, .. } = &arg1.value
                    {
                        self.assign_var(name, sym_val);
                        return CVal::bool_val(true);
                    }
                    return sym_val;
                }
                if let Some(s) = a0.as_str()
                    && let Ok(n) = s.trim().parse::<i128>()
                {
                    return CVal::int_val(n, target_ty);
                }
            }
        }

        // 7. Real sink boundary check (records concrete output for Differential Noninterference!)
        if let Some(sink_spec) = lookup_sink_spec(
            self.index.lang,
            &resolved_full,
            &resolved_method,
            arg_vals.len(),
        ) {
            // Parameterized SQL check (`cursor.execute("SELECT ... %s", (uid,))` -> safe!)
            let is_param_bound = sink_spec.allow_param_bind_second_arg
                && arg_vals.len() >= 2
                && arg_vals.first().is_some_and(|a0| !a0.tainted);
            if !is_param_bound && let Some(sink_arg) = arg_vals.get(sink_spec.arg_index) {
                self.observe_sink(sink_spec.grammar, sink_arg, span);
                // Per RFC 9110 §10.2.2, `header("Location: " . $url)` is BOTH an HTTP header
                // sink AND an RFC 3986 Open Redirect sink!
                if sink_spec.grammar == SinkGrammar::HttpHeader
                    && let Some(hdr) = sink_arg.to_display_string()
                {
                    let low = hdr.trim_start().to_ascii_lowercase();
                    if let Some(rest) = low.strip_prefix("location:") {
                        let orig_rest =
                            hdr.trim_start()[hdr.trim_start().len() - rest.len()..].trim();
                        let mut url_val = CVal::str_val(orig_rest);
                        url_val.tainted = sink_arg.tainted;
                        self.observe_sink(SinkGrammar::UrlRedirect, &url_val, span);
                    }
                }
            }
            // Note: `popen`/`shell_exec`/`file_get_contents` are BOTH sinks AND external input producers!
            if is_external_source_call(self.index.lang, &resolved_full, &resolved_method).is_some()
            {
                return self.fresh_sym_str(&resolved_full);
            }
        }

        // 8. External input producers (`$_GET`, `getParameter`, `fgets`, `recv`, `ReadLine`, etc.)
        if let Some(src_kind) =
            is_external_source_call(self.index.lang, &resolved_full, &resolved_method)
        {
            // C/C++ out-buffer I/O (`fgets(buf, n, fp)`, `recv(sock, buf, n, 0)`, `read(fd, buf, n)`, `scanf("%s", buf)`)
            if src_kind == "c-io-input" || matches!(mlow.as_str(), "fgets" | "fgetws" | "gets") {
                let buf_arg_idx = match mlow.as_str() {
                    "fgets" | "fgetws" | "gets" => Some(0),
                    "recv" | "recvfrom" | "read" => Some(1),
                    "scanf" | "wscanf" => Some(1),
                    "fscanf" | "sscanf" | "fwscanf" => Some(2),
                    _ => None,
                };
                if let Some(idx) = buf_arg_idx
                    && let Some(arg) = arg_vals.get(idx)
                {
                    match &arg.concrete {
                        Concrete::Ptr { region, .. } => {
                            if let Some(reg) = self.regions.get_mut(region.0 as usize) {
                                reg.init = InitState::Initialized;
                                reg.tainted_contents = true;
                                reg.text = Some(self.plan.string_probe.clone());
                            }
                        }
                        Concrete::VarRef { frame_depth, name } => {
                            let nt = self.get_var_type(name).unwrap_or(NumType::I32);
                            let sym = if nt.is_float() {
                                self.fresh_sym_float(nt, &resolved_full)
                            } else {
                                self.fresh_sym_int(nt, &resolved_full)
                            };
                            if let Some(f) = self.frames.get_mut(*frame_depth) {
                                f.insert(name.clone(), sym);
                            }
                        }
                        _ => {}
                    }
                }
                // Per POSIX `recv(2)` / `read(2)` / `fread(3)`, the returned byte count is
                // bounded by `len_arg` (`return <= count`), preventing OOB FPs on `buf[n] = '\0'`.
                if matches!(mlow.as_str(), "recv" | "recvfrom" | "read") {
                    if let Some((n, _)) = arg_vals.get(2).and_then(CVal::as_int) {
                        return CVal::int_val((n - 1).max(0), NumType::I64);
                    }
                    return CVal::unknown();
                }
            }
            let label = if let Some(a0) = args.first()
                && let HirExpr::Lit {
                    value: HirLiteral::Str(k),
                    ..
                } = &a0.value
            {
                format!("{resolved_full}({k})")
            } else {
                resolved_full
            };
            return self.fresh_sym_str(&label);
        }

        // 9. Container mutators (`list.add(x)`, `list.push(x)`, `map.put(k, v)`)
        if let Some(Concrete::Obj(oid)) = recv_val.as_ref().map(|v| &v.concrete) {
            if matches!(
                mlow.as_str(),
                "add" | "push" | "append" | "push_back" | "enqueue"
            ) && !arg_vals.is_empty()
            {
                if let Some(obj) = self.objects.get_mut(oid.0 as usize) {
                    if arg_vals[0].tainted {
                        obj.tainted_any = true;
                    }
                    obj.list_elems.push(arg_vals[0].clone());
                }
                return CVal::null();
            }
            if matches!(mlow.as_str(), "put" | "set" | "insert") && arg_vals.len() >= 2 {
                if let Some(obj) = self.objects.get_mut(oid.0 as usize) {
                    if arg_vals[1].tainted {
                        obj.tainted_any = true;
                    }
                    if let Some(k) = arg_vals[0].to_display_string() {
                        obj.map_entries.insert(k, arg_vals[1].clone());
                    }
                }
                return CVal::null();
            }
            if matches!(
                mlow.as_str(),
                "get" | "pop" | "peek" | "dequeue" | "at" | "front"
            ) && let Some(obj) = self.objects.get(oid.0 as usize).cloned()
            {
                if let Some(a0) = arg_vals.first() {
                    if let Some(k) = a0.as_str() {
                        if let Some(v) = obj.map_entries.get(k) {
                            return v.clone();
                        }
                    } else if let Some((idx, _)) = a0.as_int()
                        && idx >= 0
                        && let Some(v) = obj.list_elems.get(idx as usize)
                    {
                        return v.clone();
                    }
                } else if let Some(v) = obj.list_elems.first() {
                    return v.clone();
                }
                if obj.tainted_any {
                    return self.fresh_sym_str("container-get");
                }
            }
        }

        // 10. Closed-world intra-file function / method / function-pointer execution (REAL VM CALL!)
        // Check indirect function pointer call (`fp(p)` / `(*fp)(p)`) first!
        if recv_expr.is_none()
            && let Some(fn_val) = self.get_var(&resolved_method)
            && let Concrete::FnRef(target_fn) = fn_val.concrete
            && let Some(callee_fn) = self.index.top_fns.get(&target_fn).copied()
        {
            return self.exec_fn(callee_fn, arg_vals, None);
        }
        // Check class method via receiver object's concrete class first!
        if let Some(Concrete::Obj(oid)) = recv_val.as_ref().map(|v| &v.concrete)
            && let Some(cname) = self
                .objects
                .get(oid.0 as usize)
                .and_then(|o| o.class_name.clone())
            && let Some(callee_fn) = self
                .index
                .class_methods
                .get(&(cname.to_ascii_lowercase(), mlow.clone()))
                .copied()
        {
            return self.exec_fn(callee_fn, arg_vals, Some(*oid));
        }
        // Check `this.method()` or bare `method()` on current class
        if let Some(Some(this_id)) = self.this_stack.last().copied()
            && let Some(cname) = self
                .objects
                .get(this_id.0 as usize)
                .and_then(|o| o.class_name.clone())
            && let Some(callee_fn) = self
                .index
                .class_methods
                .get(&(cname.to_ascii_lowercase(), mlow.clone()))
                .copied()
        {
            return self.exec_fn(callee_fn, arg_vals, Some(this_id));
        }
        // Check top-level function or unique class method in the file
        if let Some(callee_fn) = self
            .index
            .top_fns
            .get(&mlow)
            .or_else(|| self.index.unique_methods.get(&mlow))
            .copied()
        {
            return self.exec_fn(callee_fn, arg_vals, None);
        }

        // 10b. Higher-order callback / route-registration closure execution!
        // When an external framework call (e.g. `app.get('/path', (req, res) => { ... })`,
        // `router.post(...)`, `http.HandleFunc(...)`, `items.forEach(x => ...)`) passes inline
        // `HirExpr::Closure` arguments, execute each closure body in a fresh frame with
        // symbolic request/callback parameters so sinks inside closures are proven directly!
        let is_route_reg = matches!(
            mlow.as_str(),
            "get" | "post" | "put" | "delete" | "patch" | "use" | "all" | "handle" | "handlefunc"
        );
        for arg in args {
            if let HirExpr::Closure { params, body, .. } = &arg.value
                && !body.is_empty()
                && self.call_depth < MAX_CALL_DEPTH
                && self.tick()
            {
                self.call_depth += 1;
                let mut frame = HashMap::new();
                let mut types = HashMap::new();
                for (pidx, p) in params.iter().enumerate() {
                    if let Some(nt) =
                        p.ty.as_deref()
                            .and_then(|s| NumType::parse(s, self.index.lang))
                    {
                        types.insert(p.name.clone(), nt);
                    }
                    let plow = p.name.to_ascii_lowercase();
                    let is_req_param = is_route_reg
                        && (pidx == 0
                            || matches!(
                                plow.as_str(),
                                "req" | "request" | "ctx" | "c" | "event" | "r"
                            ));
                    let pval = if is_req_param {
                        if let Some(oid) = self.alloc_obj(None) {
                            if let Some(obj) = self.objects.get_mut(oid.0 as usize) {
                                obj.tainted_any = true;
                            }
                            let mut cv = CVal::obj(oid);
                            cv.tainted = true;
                            cv
                        } else {
                            self.fresh_sym_str(&p.name)
                        }
                    } else if is_route_reg
                        && matches!(plow.as_str(), "res" | "response" | "w" | "next" | "reply")
                    {
                        CVal::unknown()
                    } else if let Some(def) = &p.default {
                        self.eval_expr(def)
                    } else {
                        CVal::unknown()
                    };
                    frame.insert(p.name.clone(), pval);
                }
                self.frames.push(frame);
                self.var_types.push(types);
                self.this_stack.push(None);
                let prev_assigned = std::mem::take(&mut self.assigned_in_current_fn);
                collect_assigned_and_macro_args(body, &mut self.assigned_in_current_fn);
                let _ = self.exec_stmts(body);
                self.assigned_in_current_fn = prev_assigned;
                self.frames.pop();
                self.var_types.pop();
                self.this_stack.pop();
                self.call_depth -= 1;
            }
        }

        // 11. Any unknown external call passing a freed pointer (`printStructLine(data)` / `printLine(data)`)
        // triggers a live Use-After-Free witness!
        for av in &arg_vals {
            if let Concrete::Ptr { region, .. } = av.concrete
                && let Some(reg) = self.regions.get_mut(region.0 as usize)
            {
                if !reg.alive {
                    let kind_label = reg.kind.label();
                    self.record_fault(
                            23,
                            span,
                            format!(
                                "freed {kind_label} pointer passed to `{resolved_full}()` (world `{}`)",
                                self.plan.probe_label
                            ),
                            format!(
                                "Use-After-Free: freed {kind_label} pointer passed to `{resolved_full}()` proven by Maple-MVM",
                            ),
                        );
                } else if reg.init == InitState::Uninitialized {
                    // Passing a live buffer pointer to an unmodeled external helper (e.g.
                    // `decodeHexWChars(payload, ...)`, `ReadFile(..., buf, ...)`) may initialize it.
                    reg.init = InitState::Initialized;
                }
            }
            // Any unknown external call receiving `&var` conservatively mutates `var`
            // (prevents CWE-457 uninit & CWE-476 null-deref FPs on C/C++ out-parameters!).
            if let Concrete::VarRef {
                frame_depth,
                ref name,
            } = av.concrete
                && let Some(f) = self.frames.get_mut(frame_depth)
                && f.get(name)
                    .is_some_and(|v| matches!(v.concrete, Concrete::Uninit | Concrete::Null))
            {
                f.insert(name.clone(), CVal::unknown());
            }
        }

        CVal::unknown()
    }

    fn eval_allocation(
        &mut self,
        full: &str,
        method: &str,
        args: &[HirArg],
        is_new: bool,
        span: Span,
    ) -> CVal {
        let mlow = method.to_ascii_lowercase();
        let arg_vals: Vec<CVal> = args.iter().map(|a| self.eval_expr(&a.value)).collect();

        // Check `new ClassName(...)` for a class defined in this file!
        if is_new
            && self.index.classes.contains_key(&mlow)
            && let Some(oid) = self.alloc_obj(Some(method.to_string()))
        {
            return CVal::obj(oid);
        }

        // Check managed collections (`new ArrayList(n)`, `new HashMap(n)`, `new List(n)`, `new Dictionary(n)`)
        if is_new
            && matches!(
                mlow.as_str(),
                "arraylist"
                    | "hashmap"
                    | "hashtable"
                    | "list"
                    | "dictionary"
                    | "vector"
                    | "hashset"
            )
        {
            if let Some(a0) = arg_vals.first()
                && let Some((cap, _)) = a0.as_int()
                && a0.is_symbolic()
                && cap > MAX_UNBOUNDED_ALLOC
            {
                self.record_fault(
                    26,
                    span,
                    format!(
                        "unbounded collection allocation `new {method}({cap})` (world `{}`)",
                        self.plan.probe_label
                    ),
                    format!(
                        "Uncontrolled memory allocation (`new {method}({cap})`) proven by Maple-MVM"
                    ),
                );
            }
            return self
                .alloc_obj(Some(method.to_string()))
                .map(CVal::obj)
                .unwrap_or_else(CVal::unknown);
        }

        // Compute `(kind, cap, elem_bytes, init)`
        let (kind, cap_val, elem_bytes, init) = match mlow.as_str() {
            "malloc" => {
                let bytes_arg = arg_vals.first().and_then(CVal::as_int).map(|(v, _)| v);
                let is_sym = arg_vals.first().is_some_and(CVal::is_symbolic);
                if let Some(sz) = bytes_arg
                    && is_sym
                    && sz > MAX_UNBOUNDED_ALLOC
                {
                    self.record_fault(
                        26,
                        span,
                        format!(
                            "unbounded `malloc({sz})` (world `{}`)",
                            self.plan.probe_label
                        ),
                        format!("Uncontrolled heap allocation `malloc({sz})` proven by Maple-MVM"),
                    );
                }
                let eb = args
                    .first()
                    .and_then(|a| extract_sizeof_factor(&a.value, self.index.lang))
                    .unwrap_or(1);
                let cap = bytes_arg
                    .map(|b| if eb > 1 { b / eb } else { b })
                    .unwrap_or(-1);
                (AllocKind::Malloc, cap, eb, InitState::Uninitialized)
            }
            "calloc" => {
                let n = arg_vals.first().and_then(CVal::as_int).map(|(v, _)| v);
                let esz = arg_vals
                    .get(1)
                    .and_then(CVal::as_int)
                    .map(|(v, _)| v)
                    .unwrap_or(1);
                if let Some(count) = n
                    && arg_vals.first().is_some_and(CVal::is_symbolic)
                    && count.saturating_mul(esz) > MAX_UNBOUNDED_ALLOC
                {
                    self.record_fault(
                            26,
                            span,
                            format!("unbounded `calloc({count}, {esz})` (world `{}`)", self.plan.probe_label),
                            format!("Uncontrolled heap allocation `calloc({count}, {esz})` proven by Maple-MVM"),
                        );
                }
                (
                    AllocKind::Malloc,
                    n.unwrap_or(-1),
                    esz.max(1),
                    InitState::Initialized,
                )
            }
            "alloca" | "_alloca" => {
                let bytes_arg = arg_vals.first().and_then(CVal::as_int).map(|(v, _)| v);
                let eb = args
                    .first()
                    .and_then(|a| extract_sizeof_factor(&a.value, self.index.lang))
                    .unwrap_or(1);
                let cap = bytes_arg
                    .map(|b| if eb > 1 { b / eb } else { b })
                    .unwrap_or(-1);
                (AllocKind::Alloca, cap, eb, InitState::Uninitialized)
            }
            "realloc" => {
                // ISO C `realloc(ptr, new_bytes)`: allocates `AllocKind::Malloc` with `args[1]`
                // size (and frees old non-null region if present).
                if let Some(Concrete::Ptr { region, .. }) = arg_vals.first().map(|v| &v.concrete)
                    && let Some(old_reg) = self.regions.get_mut(region.0 as usize)
                {
                    old_reg.alive = false;
                }
                let bytes_arg = arg_vals.get(1).and_then(CVal::as_int).map(|(v, _)| v);
                if let Some(sz) = bytes_arg
                    && arg_vals.get(1).is_some_and(CVal::is_symbolic)
                    && sz > MAX_UNBOUNDED_ALLOC
                {
                    self.record_fault(
                        26,
                        span,
                        format!(
                            "unbounded `realloc({sz})` (world `{}`)",
                            self.plan.probe_label
                        ),
                        format!("Uncontrolled heap allocation `realloc({sz})` proven by Maple-MVM"),
                    );
                }
                let eb = args
                    .get(1)
                    .and_then(|a| extract_sizeof_factor(&a.value, self.index.lang))
                    .unwrap_or(1);
                let cap = bytes_arg
                    .map(|b| if eb > 1 { b / eb } else { b })
                    .unwrap_or(-1);
                (AllocKind::Malloc, cap, eb, InitState::Uninitialized)
            }
            _ => {
                // `new T[N]` or `new T`
                let is_arr = full.contains('[') || !arg_vals.is_empty();
                let cap = arg_vals.first().and_then(CVal::as_int).map(|(v, _)| v);
                if let Some(c) = cap {
                    if arg_vals.first().is_some_and(CVal::is_symbolic) && c > MAX_UNBOUNDED_ALLOC {
                        self.record_fault(
                            26,
                            span,
                            format!(
                                "unbounded array allocation `new {full}[{c}]` (world `{}`)",
                                self.plan.probe_label
                            ),
                            format!(
                                "Uncontrolled array allocation of size `{c}` proven by Maple-MVM"
                            ),
                        );
                    }
                    if c < 0 {
                        self.record_fault(
                            26,
                            span,
                            format!(
                                "negative array allocation size `{c}` (world `{}`)",
                                self.plan.probe_label
                            ),
                            format!("Negative array allocation size `{c}` proven by Maple-MVM"),
                        );
                    }
                }
                let kind = if matches!(self.index.lang, "java" | "csharp") {
                    AllocKind::Managed
                } else if is_arr {
                    AllocKind::NewArray
                } else {
                    AllocKind::NewScalar
                };
                let init = if matches!(self.index.lang, "java" | "csharp") {
                    InitState::Initialized
                } else {
                    InitState::Uninitialized
                };
                let eb = elem_bytes_from_type(full, self.index.lang);
                (kind, cap.unwrap_or(1), eb, init)
            }
        };

        if let Some(rid) = self.alloc_region(kind, cap_val, elem_bytes, init, span) {
            CVal::ptr(rid, 0)
        } else {
            CVal::unknown()
        }
    }

    fn eval_deallocation(&mut self, op: &str, ptr: &CVal, span: Span) {
        let Concrete::Ptr { region, offset } = ptr.concrete else {
            return;
        };
        let Some(reg) = self.regions.get_mut(region.0 as usize) else {
            return;
        };
        let reg_kind = reg.kind;
        let was_alive = reg.alive;
        if !was_alive {
            self.record_fault(
                24,
                span,
                format!(
                    "double `{op}` on {} allocation (world `{}`)",
                    reg_kind.label(),
                    self.plan.probe_label
                ),
                format!(
                    "Double free (`{op}` on already-freed {} allocation) proven by Maple-MVM",
                    reg_kind.label()
                ),
            );
            return;
        }
        reg.alive = false;
        reg.free_span = Some((span.start, span.end));

        // CWE-761: free pointer not at start of allocation
        if offset != 0 {
            self.record_fault(
                30,
                span,
                format!(
                    "`{op}` called on pointer at non-zero offset `{offset}` from {} base (world `{}`)",
                    reg_kind.label(),
                    self.plan.probe_label
                ),
                format!(
                    "Invalid `{op}` of pointer at offset `{offset}` from buffer start proven by Maple-MVM"
                ),
            );
            return;
        }
        // CWE-590: free of non-heap memory (Stack / Alloca / StringLit)
        if !reg_kind.is_heap_manual() {
            self.record_fault(
                30,
                span,
                format!(
                    "`{op}` called on non-heap {} memory (world `{}`)",
                    reg_kind.label(),
                    self.plan.probe_label
                ),
                format!(
                    "Free of non-heap {} memory (`{op}`) proven by Maple-MVM",
                    reg_kind.label()
                ),
            );
            return;
        }
        // CWE-762: mismatched allocation / deallocation family (`malloc` vs `delete`, `new` vs `delete[]`)
        let mismatch = !matches!(
            (reg_kind, op),
            (AllocKind::Malloc, "free")
                | (AllocKind::NewScalar, "delete")
                | (AllocKind::NewArray, "delete[]")
        );
        if mismatch {
            self.record_fault(
                30,
                span,
                format!(
                    "mismatched deallocation: `{}` freed with `{op}` (world `{}`)",
                    reg_kind.label(),
                    self.plan.probe_label
                ),
                format!(
                    "Mismatched memory management (`{}` freed with `{op}`) proven by Maple-MVM",
                    reg_kind.label()
                ),
            );
        }
    }

    fn eval_regex_call(
        &mut self,
        full: &str,
        mlow: &str,
        recv: Option<&CVal>,
        args: &[CVal],
    ) -> Option<CVal> {
        // Identify `(pattern, subject, require_full)` across PHP, Python, Java, C#, JS, C++
        let (pat_str, subj_val, require_full) = match mlow {
            "preg_match" => (args.first()?.as_str()?, args.get(1)?, false),
            "fullmatch" => (args.first()?.as_str()?, args.get(1)?, true),
            "match" | "search" => {
                if args.len() >= 2 {
                    (args[0].as_str()?, &args[1], false)
                } else {
                    (args.first()?.as_str()?, recv?, false)
                }
            }
            "ismatch" => {
                if args.len() >= 2 {
                    (args[1].as_str()?, &args[0], false)
                } else {
                    return None;
                }
            }
            "matches" => {
                if full.to_ascii_lowercase().contains("pattern") && args.len() >= 2 {
                    (args[0].as_str()?, &args[1], true)
                } else if let (Some(r), Some(a0)) = (recv, args.first()) {
                    (a0.as_str()?, r, true)
                } else {
                    return None;
                }
            }
            "regex_match" => (args.get(1)?.as_str()?, args.first()?, true),
            _ => return None,
        };

        let subj_str = subj_val.as_str()?;
        let rx = CompiledRegex::compile(pat_str, require_full)?;
        let matched = rx.is_match(subj_str, require_full);

        // If a string probe (benign OR adversarial) was REJECTED by this regex guard, enqueue a
        // regex-adapted probe satisfying the regex so execution explores the guarded body!
        if !matched && subj_val.tainted {
            self.observed_branches.push(ObservedBranch::RegexGuard {
                pattern: pat_str.to_string(),
                anchored: rx.anchored_full,
                accepted_ascii: rx.accepted_ascii,
            });
        }

        if mlow == "preg_match" {
            Some(CVal::int_val(i128::from(matched), NumType::I32))
        } else {
            Some(CVal::bool_val(matched))
        }
    }

    fn eval_stdlib_string_call(
        &mut self,
        full: &str,
        mlow: &str,
        recv: Option<&CVal>,
        raw_args: &[HirArg],
        args: &[CVal],
        _span: Span,
    ) -> Option<CVal> {
        let wrap = |s: String, tainted: bool| {
            let mut cv = CVal::str_val(s);
            cv.tainted = tainted;
            cv
        };

        match mlow {
            "htmlentities" | "htmlspecialchars" | "htmlencode" | "escapehtml" | "escapehtml4" => {
                let a0 = args.first()?;
                let s = a0.to_display_string()?;
                // Inspect PHP flags (`ENT_QUOTES` vs `ENT_NOQUOTES` vs default `ENT_COMPAT`)
                let flags_text = raw_args
                    .get(1)
                    .map(|a| canonical_expr_key(&a.value).to_ascii_uppercase())
                    .unwrap_or_default();
                let esc_single = flags_text.contains("ENT_QUOTES")
                    || matches!(mlow, "htmlencode" | "escapehtml" | "escapehtml4");
                let esc_double = !flags_text.contains("ENT_NOQUOTES");
                Some(wrap(
                    exec_html_escape(&s, esc_single, esc_double),
                    a0.tainted,
                ))
            }
            "escape" if full.to_ascii_lowercase().contains("html") => {
                let a0 = args.first()?;
                Some(wrap(
                    exec_html_escape(&a0.to_display_string()?, true, true),
                    a0.tainted,
                ))
            }
            "addslashes"
            | "mysqli_real_escape_string"
            | "mysql_real_escape_string"
            | "pg_escape_string"
            | "sqlite_escape_string" => {
                let a = if matches!(mlow, "mysqli_real_escape_string") && args.len() >= 2 {
                    &args[1]
                } else {
                    args.first()?
                };
                Some(wrap(exec_addslashes(&a.to_display_string()?), a.tainted))
            }
            "urlencode" | "encode"
                if mlow == "urlencode" || full.to_ascii_lowercase().contains("url") =>
            {
                let a0 = args.first()?;
                Some(wrap(
                    exec_urlencode(&a0.to_display_string()?, true),
                    a0.tainted,
                ))
            }
            "rawurlencode" | "encodeuricomponent" | "escapedatastring" => {
                let a0 = args.first()?;
                Some(wrap(
                    exec_urlencode(&a0.to_display_string()?, false),
                    a0.tainted,
                ))
            }
            "strip_tags" => {
                let a0 = args.first()?;
                Some(wrap(exec_strip_tags(&a0.to_display_string()?), a0.tainted))
            }
            "escapeshellarg" | "quote"
                if mlow == "escapeshellarg" || full.to_ascii_lowercase().contains("shlex") =>
            {
                let a0 = args.first()?;
                Some(wrap(exec_shell_quote(&a0.to_display_string()?), a0.tainted))
            }
            "escapeshellcmd" => {
                let a0 = args.first()?;
                Some(wrap(
                    exec_escapeshellcmd(&a0.to_display_string()?),
                    a0.tainted,
                ))
            }
            "ldap_escape" => {
                let a0 = args.first()?;
                Some(wrap(exec_ldap_escape(&a0.to_display_string()?), a0.tainted))
            }
            "filter_var" => {
                let a0 = args.first()?;
                let s = a0.to_display_string()?;
                let filter_name = raw_args
                    .get(1)
                    .map(|a| canonical_expr_key(&a.value))
                    .unwrap_or_default();
                let upper_f = filter_name.trim().to_ascii_uppercase();
                match exec_php_filter_var(&s, &filter_name)? {
                    FilterVarResult::StringOut(out) => Some(wrap(out, a0.tainted)),
                    FilterVarResult::BoolOut(ok) => {
                        if ok {
                            Some(wrap(s, a0.tainted))
                        } else {
                            // Concolic Validator-Guided Probe Synthesis: enqueue probes that
                            // satisfy this validator so execution enters the guarded body!
                            if a0.tainted {
                                if upper_f == "FILTER_VALIDATE_EMAIL" {
                                    self.observed_branches.push(ObservedBranch::ValidatorGuard {
                                        label: "email".to_string(),
                                        benign_probe: "a@b.com".to_string(),
                                        attack_probe: "a'or'1'='1@b.com".to_string(),
                                    });
                                } else if upper_f == "FILTER_VALIDATE_URL" {
                                    self.observed_branches.push(ObservedBranch::ValidatorGuard {
                                        label: "url".to_string(),
                                        benign_probe: "https://safe.example/ok".to_string(),
                                        attack_probe: "https://evil.example/'\"<svg>;id"
                                            .to_string(),
                                    });
                                }
                            }
                            Some(CVal::bool_val(false))
                        }
                    }
                }
            }
            "urldecode" | "decodeuricomponent" => {
                let a0 = args.first()?;
                Some(wrap(
                    exec_urldecode(&a0.to_display_string()?, true),
                    a0.tainted,
                ))
            }
            "rawurldecode" => {
                let a0 = args.first()?;
                Some(wrap(
                    exec_urldecode(&a0.to_display_string()?, false),
                    a0.tainted,
                ))
            }
            "base64_encode" | "btoa" | "encodetostring" => {
                let a0 = args.first()?;
                Some(wrap(
                    exec_base64_encode(a0.to_display_string()?.as_bytes()),
                    a0.tainted,
                ))
            }
            "base64_decode" | "atob" | "frombase64string" => {
                let a0 = args.first()?;
                Some(wrap(
                    exec_base64_decode(&a0.to_display_string()?),
                    a0.tainted,
                ))
            }
            "sprintf" | "format" => {
                let fmt_arg = args.first()?;
                let fmt_s = fmt_arg.to_display_string()?;
                let mut rest = Vec::new();
                let mut any_tainted = fmt_arg.tainted;
                for a in args.iter().skip(1) {
                    if a.tainted {
                        any_tainted = true;
                    }
                    rest.push(a.to_display_string().unwrap_or_default());
                }
                Some(wrap(exec_sprintf(&fmt_s, &rest), any_tainted))
            }
            "str_replace" | "str_ireplace" => {
                let search = args.first()?.to_display_string()?;
                let repl = args.get(1)?.to_display_string()?;
                let subj = args.get(2)?;
                let out = subj.to_display_string()?.replace(&search, &repl);
                Some(wrap(out, subj.tainted))
            }
            "replace" => {
                let r = recv?;
                let search = args.first()?.to_display_string()?;
                let repl = args.get(1)?.to_display_string()?;
                let out = r.to_display_string()?.replace(&search, &repl);
                Some(wrap(out, r.tainted))
            }
            "preg_replace" | "sub" => {
                let pat = args.first()?.to_display_string()?;
                let repl = args.get(1)?.to_display_string()?;
                let subj = args.get(2)?;
                let out = exec_regex_replace(&pat, &repl, &subj.to_display_string()?);
                Some(wrap(out, subj.tainted))
            }
            "replaceall" => {
                let r = recv?;
                let pat = args.first()?.to_display_string()?;
                let repl = args.get(1)?.to_display_string()?;
                let out = exec_regex_replace(&pat, &repl, &r.to_display_string()?);
                Some(wrap(out, r.tainted))
            }
            "trim" | "strip" | "ltrim" | "rtrim" => {
                let src = recv.or_else(|| args.first())?;
                Some(wrap(
                    src.to_display_string()?.trim().to_string(),
                    src.tainted,
                ))
            }
            "strtolower" | "tolowercase" | "lower" => {
                let src = recv.or_else(|| args.first())?;
                Some(wrap(
                    src.to_display_string()?.to_ascii_lowercase(),
                    src.tainted,
                ))
            }
            "strtoupper" | "touppercase" | "upper" => {
                let src = recv.or_else(|| args.first())?;
                Some(wrap(
                    src.to_display_string()?.to_ascii_uppercase(),
                    src.tainted,
                ))
            }
            "substr" | "substring" | "slice" => {
                let (src, start_idx, len_opt) = if let Some(r) = recv {
                    (
                        r,
                        args.first()
                            .and_then(CVal::as_int)
                            .map(|(v, _)| v)
                            .unwrap_or(0),
                        args.get(1).and_then(CVal::as_int).map(|(v, _)| v),
                    )
                } else {
                    (
                        args.first()?,
                        args.get(1)
                            .and_then(CVal::as_int)
                            .map(|(v, _)| v)
                            .unwrap_or(0),
                        args.get(2).and_then(CVal::as_int).map(|(v, _)| v),
                    )
                };
                let s = src.to_display_string()?;
                let chars: Vec<char> = s.chars().collect();
                let start = start_idx.max(0) as usize;
                if start >= chars.len() {
                    return Some(wrap(String::new(), src.tainted));
                }
                let end = match len_opt {
                    Some(l) if mlow == "substr" => (start + l.max(0) as usize).min(chars.len()),
                    Some(e) => (e.max(0) as usize).min(chars.len()),
                    None => chars.len(),
                };
                let sub: String = if end >= start {
                    chars[start..end].iter().collect()
                } else {
                    String::new()
                };
                Some(wrap(sub, src.tainted))
            }
            "split" | "explode" => {
                let (delim, src) = if mlow == "explode" {
                    (args.first()?.to_display_string()?, args.get(1)?)
                } else {
                    (args.first()?.to_display_string()?, recv?)
                };
                let s = src.to_display_string()?;
                let oid = self.alloc_obj(None)?;
                let parts: Vec<CVal> = s
                    .split(&delim)
                    .take(32)
                    .map(|p| wrap(p.to_string(), src.tainted))
                    .collect();
                if let Some(obj) = self.objects.get_mut(oid.0 as usize) {
                    obj.list_elems = parts;
                    obj.tainted_any = src.tainted;
                }
                Some(CVal::obj(oid))
            }
            "basename" => {
                let a0 = args.first()?;
                let s = a0.to_display_string()?;
                let base = s.rsplit(['/', '\\']).next().unwrap_or(&s).to_string();
                Some(wrap(base, a0.tainted))
            }
            "equals" => {
                let rv = recv?;
                let av = args.first()?;
                let r = rv.to_display_string()?;
                let a0 = av.to_display_string()?;
                let ok = r == a0;
                if !ok {
                    if let Provenance::Symbolic { sym_id, .. } = &rv.prov
                        && !av.is_symbolic()
                        && !a0.is_empty()
                        && a0.len() <= 64
                    {
                        self.observed_branches.push(ObservedBranch::StringEq {
                            sym_id: sym_id.0,
                            target: a0,
                        });
                    } else if let Provenance::Symbolic { sym_id, .. } = &av.prov
                        && !rv.is_symbolic()
                        && !r.is_empty()
                        && r.len() <= 64
                    {
                        self.observed_branches.push(ObservedBranch::StringEq {
                            sym_id: sym_id.0,
                            target: r,
                        });
                    }
                }
                Some(CVal::bool_val(ok))
            }
            "equalsignorecase" => {
                let rv = recv?;
                let av = args.first()?;
                let r = rv.to_display_string()?;
                let a0 = av.to_display_string()?;
                let ok = r.eq_ignore_ascii_case(&a0);
                if !ok {
                    if let Provenance::Symbolic { sym_id, .. } = &rv.prov
                        && !av.is_symbolic()
                        && !a0.is_empty()
                        && a0.len() <= 64
                    {
                        self.observed_branches.push(ObservedBranch::StringEq {
                            sym_id: sym_id.0,
                            target: a0,
                        });
                    } else if let Provenance::Symbolic { sym_id, .. } = &av.prov
                        && !rv.is_symbolic()
                        && !r.is_empty()
                        && r.len() <= 64
                    {
                        self.observed_branches.push(ObservedBranch::StringEq {
                            sym_id: sym_id.0,
                            target: r,
                        });
                    }
                }
                Some(CVal::bool_val(ok))
            }
            "contains" | "includes" => {
                if let Some(Concrete::Obj(oid)) = recv.map(|v| &v.concrete) {
                    let needle = args.first()?.to_display_string()?;
                    let found = self.objects.get(oid.0 as usize).is_some_and(|obj| {
                        obj.map_entries.contains_key(&needle)
                            || obj
                                .list_elems
                                .iter()
                                .any(|e| e.to_display_string().as_deref() == Some(needle.as_str()))
                    });
                    return Some(CVal::bool_val(found));
                }
                let r = recv?.to_display_string()?;
                let a0 = args.first()?.to_display_string()?;
                Some(CVal::bool_val(r.contains(&a0)))
            }
            "in_array" => {
                let needle = args.first()?.to_display_string()?;
                let hay = args.get(1)?;
                if let Concrete::Obj(oid) = hay.concrete {
                    let found = self.objects.get(oid.0 as usize).is_some_and(|obj| {
                        obj.list_elems
                            .iter()
                            .any(|e| e.to_display_string().as_deref() == Some(needle.as_str()))
                            || obj
                                .map_entries
                                .values()
                                .any(|e| e.to_display_string().as_deref() == Some(needle.as_str()))
                    });
                    return Some(CVal::bool_val(found));
                }
                None
            }
            "array" => {
                let oid = self.alloc_obj(None)?;
                let mut tainted = false;
                let mut elems = Vec::with_capacity(args.len().min(64));
                for a in args.iter().take(64) {
                    if a.tainted {
                        tainted = true;
                    }
                    elems.push(a.clone());
                }
                if let Some(obj) = self.objects.get_mut(oid.0 as usize) {
                    obj.list_elems = elems;
                    obj.tainted_any = tainted;
                }
                Some(CVal::obj(oid))
            }
            "startswith" => {
                let rv = recv?;
                let r = rv.to_display_string()?;
                let a0 = args.first()?.to_display_string()?;
                let ok = r.starts_with(&a0);
                if !ok && rv.tainted && !a0.is_empty() && a0.len() <= 64 {
                    self.observed_branches.push(ObservedBranch::ValidatorGuard {
                        label: format!("startsWith({a0})"),
                        benign_probe: format!("{a0}mapleok"),
                        attack_probe: format!("{a0}a'\"<svg>;id/../../evil"),
                    });
                }
                Some(CVal::bool_val(ok))
            }
            "endswith" => {
                let rv = recv?;
                let r = rv.to_display_string()?;
                let a0 = args.first()?.to_display_string()?;
                let ok = r.ends_with(&a0);
                if !ok && rv.tainted && !a0.is_empty() && a0.len() <= 64 {
                    self.observed_branches.push(ObservedBranch::ValidatorGuard {
                        label: format!("endsWith({a0})"),
                        benign_probe: format!("mapleok{a0}"),
                        attack_probe: format!("a'\"<svg>;id/../../{a0}"),
                    });
                }
                Some(CVal::bool_val(ok))
            }
            "charat" => {
                let r = recv?;
                let s = r.to_display_string()?;
                let (idx, _) = args.first()?.as_int()?;
                if idx >= 0
                    && let Some(ch) = s.chars().nth(idx as usize)
                {
                    return Some(wrap(ch.to_string(), r.tainted));
                }
                None
            }
            "indexof" | "find" => {
                let r = recv?.to_display_string()?;
                let needle = args.first()?.to_display_string()?;
                let pos = r.find(&needle).map(|i| i as i128).unwrap_or(-1);
                Some(CVal::int_val(pos, NumType::I32))
            }
            "lastindexof" | "rfind" => {
                let r = recv?.to_display_string()?;
                let needle = args.first()?.to_display_string()?;
                let pos = r.rfind(&needle).map(|i| i as i128).unwrap_or(-1);
                Some(CVal::int_val(pos, NumType::I32))
            }
            "strpos" => {
                let hay = args.first()?.to_display_string()?;
                let needle = args.get(1)?.to_display_string()?;
                match hay.find(&needle) {
                    Some(i) => Some(CVal::int_val(i as i128, NumType::I32)),
                    None => Some(CVal::bool_val(false)),
                }
            }
            "is_resource" => {
                let a0 = args.first()?;
                Some(CVal::bool_val(!matches!(
                    a0.concrete,
                    Concrete::Null | Concrete::Bool(false)
                )))
            }
            "len" | "length" | "mb_strlen" => {
                let target = recv.or_else(|| args.first())?;
                match &target.concrete {
                    Concrete::Str(s) => Some(CVal::int_val(s.len() as i128, NumType::I32)),
                    Concrete::Obj(oid) => self.objects.get(oid.0 as usize).map(|o| {
                        let n = if !o.list_elems.is_empty() {
                            o.list_elems.len()
                        } else {
                            o.map_entries.len()
                        };
                        CVal::int_val(n as i128, NumType::I32)
                    }),
                    Concrete::Ptr { region, .. } => self
                        .regions
                        .get(region.0 as usize)
                        .filter(|r| r.cap >= 0)
                        .map(|r| CVal::int_val(r.cap, NumType::I32)),
                    _ => None,
                }
            }
            "strcmp" => {
                let a0 = args.first()?.to_display_string()?;
                let a1 = args.get(1)?.to_display_string()?;
                let ord = match a0.cmp(&a1) {
                    std::cmp::Ordering::Less => -1,
                    std::cmp::Ordering::Equal => 0,
                    std::cmp::Ordering::Greater => 1,
                };
                Some(CVal::int_val(ord, NumType::I32))
            }
            _ => None,
        }
    }

    fn eval_c_buffer_call(&mut self, mlow: &str, args: &[CVal], span: Span) -> Option<CVal> {
        match mlow {
            "strlen" | "wcslen" => {
                let a0 = args.first()?;
                match &a0.concrete {
                    Concrete::Ptr { region, offset } => {
                        let reg = self.regions.get(region.0 as usize)?;
                        if let Some(clen) = reg.content_len {
                            return Some(CVal::int_val((clen - offset).max(0), NumType::U64));
                        }
                        if let Some(ref txt) = reg.text {
                            return Some(CVal::int_val(txt.len() as i128, NumType::U64));
                        }
                        if reg.cap > 0 {
                            return Some(CVal::int_val(
                                (reg.cap - offset - 1).max(0),
                                NumType::U64,
                            ));
                        }
                    }
                    Concrete::Str(s) => return Some(CVal::int_val(s.len() as i128, NumType::U64)),
                    _ => {}
                }
                None
            }
            "memset" | "wmemset" => {
                let dst = args.first()?;
                let ch_val = args.get(1)?;
                let (n, _) = args.get(2)?.as_int()?;
                let is_wide = mlow == "wmemset";
                if let Concrete::VarRef {
                    frame_depth,
                    ref name,
                } = dst.concrete
                {
                    let replacement = self
                        .alloc_obj(None)
                        .map(CVal::obj)
                        .unwrap_or_else(CVal::unknown);
                    if let Some(f) = self.frames.get_mut(frame_depth) {
                        f.insert(name.clone(), replacement);
                    }
                    return Some(dst.clone());
                }
                if let Concrete::Ptr { region, offset } = dst.concrete
                    && let Some(reg) = self.regions.get(region.0 as usize).cloned()
                {
                    let write_elems = if is_wide {
                        n
                    } else {
                        n.saturating_add(reg.elem_bytes - 1) / reg.elem_bytes
                    };
                    if reg.cap >= 0 && offset.saturating_add(write_elems) > reg.cap {
                        self.record_fault(
                                26,
                                span,
                                format!(
                                    "`{mlow}` writes `{write_elems}` elements into capacity `{}` at offset `{offset}` (world `{}`)",
                                    reg.cap, self.plan.probe_label
                                ),
                                format!("Buffer overflow in `{mlow}` proven by Maple-MVM"),
                            );
                    }
                    if let Some(r) = self.regions.get_mut(region.0 as usize) {
                        r.init = InitState::Initialized;
                        if ch_val.as_int().map(|(v, _)| v) != Some(0) {
                            r.content_len = Some(write_elems);
                        } else {
                            r.content_len = Some(0);
                        }
                    }
                }
                Some(dst.clone())
            }
            "memcpy" | "memmove" | "wmemcpy" | "wmemmove" => {
                let dst = args.first()?;
                let src = args.get(1)?;
                if let Concrete::VarRef {
                    frame_depth,
                    ref name,
                } = dst.concrete
                {
                    if let Some(f) = self.frames.get_mut(frame_depth) {
                        f.insert(name.clone(), CVal::unknown());
                    }
                    return Some(dst.clone());
                }
                let (n, _) = args.get(2)?.as_int()?;
                let is_wide = mlow.starts_with('w');
                if let Concrete::Ptr { region, offset } = dst.concrete
                    && let Some(reg) = self.regions.get(region.0 as usize).cloned()
                {
                    let elems = if is_wide {
                        n
                    } else {
                        n.saturating_add(reg.elem_bytes - 1) / reg.elem_bytes
                    };
                    if reg.cap >= 0 && (offset < 0 || offset.saturating_add(elems) > reg.cap) {
                        self.record_fault(
                                26,
                                span,
                                format!(
                                    "`{mlow}` writes `{elems}` elements into destination capacity `{}` at offset `{offset}` (world `{}`)",
                                    reg.cap, self.plan.probe_label
                                ),
                                format!("Buffer overflow in `{mlow}` proven by Maple-MVM"),
                            );
                    }
                    if let Some(r) = self.regions.get_mut(region.0 as usize) {
                        r.init = InitState::Initialized;
                    }
                }
                if let Concrete::Ptr { region, offset } = src.concrete
                    && let Some(reg) = self.regions.get(region.0 as usize).cloned()
                {
                    let elems = if is_wide {
                        n
                    } else {
                        n.saturating_add(reg.elem_bytes - 1) / reg.elem_bytes
                    };
                    if reg.cap >= 0 && (offset < 0 || offset.saturating_add(elems) > reg.cap) {
                        self.record_fault(
                                27,
                                span,
                                format!(
                                    "`{mlow}` reads `{elems}` elements from source capacity `{}` at offset `{offset}` (world `{}`)",
                                    reg.cap, self.plan.probe_label
                                ),
                                format!("Buffer over-read in `{mlow}` proven by Maple-MVM"),
                            );
                    }
                }
                Some(dst.clone())
            }
            "strcpy" | "wcscpy" | "strcat" | "wcscat" => {
                let dst = args.first()?;
                let src = args.get(1)?;
                let src_len = match &src.concrete {
                    Concrete::Ptr { region, offset } => self
                        .regions
                        .get(region.0 as usize)
                        .and_then(|r| r.content_len.map(|l| (l - offset).max(0))),
                    Concrete::Str(s) => Some(s.len() as i128),
                    _ => None,
                };
                if let (Concrete::Ptr { region, offset }, Some(slen)) =
                    (dst.concrete.clone(), src_len)
                    && let Some(reg) = self.regions.get(region.0 as usize).cloned()
                {
                    let needed = slen.saturating_add(1);
                    if reg.cap >= 0 && (offset < 0 || offset.saturating_add(needed) > reg.cap) {
                        self.record_fault(
                                26,
                                span,
                                format!(
                                    "`{mlow}` copies `{needed}` elements (incl. NUL) into capacity `{}` at offset `{offset}` (world `{}`)",
                                    reg.cap, self.plan.probe_label
                                ),
                                format!("Buffer overflow in `{mlow}` proven by Maple-MVM"),
                            );
                    }
                    if let Some(r) = self.regions.get_mut(region.0 as usize) {
                        r.init = InitState::Initialized;
                        r.content_len = Some(slen);
                    }
                }
                Some(dst.clone())
            }
            "strncpy" | "wcsncpy" | "strncat" | "wcsncat" => {
                let dst = args.first()?;
                let (n, _) = args.get(2)?.as_int()?;
                if let Concrete::Ptr { region, offset } = dst.concrete
                    && let Some(reg) = self.regions.get(region.0 as usize).cloned()
                {
                    if reg.cap >= 0 && (offset < 0 || offset.saturating_add(n) > reg.cap) {
                        self.record_fault(
                                26,
                                span,
                                format!(
                                    "`{mlow}` writes `{n}` elements into capacity `{}` at offset `{offset}` (world `{}`)",
                                    reg.cap, self.plan.probe_label
                                ),
                                format!("Buffer overflow in `{mlow}` proven by Maple-MVM"),
                            );
                    }
                    if let Some(r) = self.regions.get_mut(region.0 as usize) {
                        r.init = InitState::Initialized;
                    }
                }
                Some(dst.clone())
            }
            "snprintf" | "_snprintf" | "snwprintf" | "_snwprintf" => {
                let dst = args.first()?;
                let (n, _) = args.get(1)?.as_int()?;
                if let Concrete::Ptr { region, offset } = dst.concrete
                    && let Some(reg) = self.regions.get(region.0 as usize).cloned()
                {
                    if reg.cap >= 0 && (offset < 0 || offset.saturating_add(n) > reg.cap) {
                        self.record_fault(
                                26,
                                span,
                                format!(
                                    "`{mlow}` bound `{n}` exceeds destination capacity `{}` at offset `{offset}` (world `{}`)",
                                    reg.cap, self.plan.probe_label
                                ),
                                format!(
                                    "Buffer overflow in `{mlow}` (count `{n}` > capacity `{}`) proven by Maple-MVM",
                                    reg.cap
                                ),
                            );
                    }
                    if let Some(r) = self.regions.get_mut(region.0 as usize) {
                        r.init = InitState::Initialized;
                    }
                }
                // Also check format-string injection on arg 2!
                if let Some(fmt_arg) = args.get(2) {
                    self.observe_sink(SinkGrammar::FormatString, fmt_arg, span);
                }
                Some(CVal::int_val(n, NumType::I32))
            }
            _ => None,
        }
    }
}

// =============================================================================
// Public Multi-World Concolic & Differential Driver
// =============================================================================

/// Complete outcome of executing Maple-MVM on a file:
/// 1. `findings`: proof-carrying vulnerabilities backed by concrete witnesses.
/// 2. `certified_safe`: `(rule_id, (start_byte, end_byte))` sink sites where Maple-MVM
///    concretely executed BOTH benign and all grammar-adversarial probes without budget
///    exhaustion and formally proved structural noninterference (`AST(attack) == AST(benign)`).
#[derive(Clone, Debug, Default)]
pub struct VmOutcome {
    pub findings: Vec<VmFinding>,
    pub certified_safe: Vec<(u32, (u32, u32))>,
}

/// Executes Maple-MVM across all entry functions and top-level statements in `hir`,
/// returning deduplicated proof-carrying [`VmFinding`]s backed by concrete witnesses.
pub fn execute_hir_file(hir: &HirFile, source: &str) -> Vec<VmFinding> {
    analyze_hir_file_with_host(hir, source, None).findings
}

/// Same as [`execute_hir_file`], with an optional host-document wrapper lookup for
/// embedded template sinks (e.g. PHP-in-HTML `<style>` / `<script>` / attribute lifting).
pub fn execute_hir_file_with_host(
    hir: &HirFile,
    source: &str,
    host_lookup: Option<HostContextLookup<'_>>,
) -> Vec<VmFinding> {
    analyze_hir_file_with_host(hir, source, host_lookup).findings
}

/// Full Dual-Oracle Maple-MVM execution returning BOTH concrete vulnerability witnesses
/// AND formally certified noninterferent (safe) sink sites.
pub fn analyze_hir_file_with_host(
    hir: &HirFile,
    source: &str,
    host_lookup: Option<HostContextLookup<'_>>,
) -> VmOutcome {
    let index = FileIndex::build(hir, source);
    let mut findings: Vec<VmFinding> = Vec::new();
    let mut seen_findings: HashSet<(u32, u32, u32)> = HashSet::new();
    let mut certified_safe: Vec<(u32, (u32, u32))> = Vec::new();
    let mut seen_safe: HashSet<(u32, u32, u32)> = HashSet::new();

    let mut merge = |u: VmOutcome| {
        for f in u.findings {
            let key = (f.rule_id, f.span.0, f.span.1);
            if seen_findings.insert(key) {
                findings.push(f);
            }
        }
        for (rid, sp) in u.certified_safe {
            let key = (rid, sp.0, sp.1);
            if seen_safe.insert(key) {
                certified_safe.push((rid, sp));
            }
        }
    };

    // Collect all runnable units: top-level script, top-level functions, and class methods
    if !hir.top_stmts.is_empty() {
        merge(analyze_unit(
            &index,
            host_lookup,
            RunUnit::TopStmts(&hir.top_stmts),
        ));
    }
    for func in &hir.functions {
        if !func.body.is_empty() && !func.is_test {
            merge(analyze_unit(&index, host_lookup, RunUnit::Func(func)));
        }
    }
    for cls in &hir.classes {
        for m in &cls.methods {
            if !m.body.is_empty() && !m.is_test {
                merge(analyze_unit(&index, host_lookup, RunUnit::Func(m)));
            }
        }
    }

    // Never certify safe any `(rule_id, span)` that also produced a concrete violation!
    certified_safe.retain(|(rid, sp)| !seen_findings.contains(&(*rid, sp.0, sp.1)));

    VmOutcome {
        findings,
        certified_safe,
    }
}

pub(crate) enum RunUnit<'a> {
    TopStmts(&'a [HirStmt]),
    Func(&'a HirFn),
}

pub(crate) fn is_route_handler(func: &HirFn) -> bool {
    func.annotations.iter().any(|a| {
        let al = a.to_ascii_lowercase();
        al.contains("mapping")
            || al.contains("route")
            || al.contains("httpget")
            || al.contains("httppost")
            || al.contains("get")
            || al.contains("post")
    })
}

fn run_single_world<'a>(
    index: &'a FileIndex<'a>,
    host_lookup: Option<HostContextLookup<'a>>,
    unit: &RunUnit<'a>,
    plan: WorldPlan,
) -> Vm<'a> {
    let mut vm = Vm::new(index, host_lookup, plan);
    match unit {
        RunUnit::TopStmts(stmts) => {
            let _ = vm.exec_stmts(stmts);
        }
        RunUnit::Func(func) => {
            // Seed route-handler / entrypoint parameters and WP/SMT witness overrides
            let route = is_route_handler(func);
            let mut seed_args = Vec::with_capacity(func.params.len());
            for p in &func.params {
                if let Some(&iv) = vm.plan.int_name_overrides.get(&p.name) {
                    let nt =
                        p.ty.as_deref()
                            .and_then(|s| NumType::parse(s, index.lang))
                            .unwrap_or(NumType::I32);
                    if route {
                        seed_args.push(vm.fresh_sym_int(nt, &p.name));
                    } else {
                        seed_args.push(CVal::int_val(iv, nt));
                    }
                } else if vm.plan.str_name_overrides.contains_key(&p.name) {
                    seed_args.push(vm.fresh_sym_str(&p.name));
                } else if route {
                    if let Some(nt) = p.ty.as_deref().and_then(|s| NumType::parse(s, index.lang)) {
                        seed_args.push(vm.fresh_sym_int(nt, &p.name));
                    } else {
                        seed_args.push(vm.fresh_sym_str(&p.name));
                    }
                } else {
                    seed_args.push(CVal::unknown());
                }
            }
            let _ = vm.exec_fn(func, seed_args, None);
        }
    }
    vm
}

fn analyze_unit<'a>(
    index: &'a FileIndex<'a>,
    host_lookup: Option<HostContextLookup<'a>>,
    unit: RunUnit<'a>,
) -> VmOutcome {
    let mut out = Vec::new();
    let mut certified_safe = Vec::new();

    // -------------------------------------------------------------------------
    // Phase A: Backward-Demand WP Slicing & Bidirectional SMT Verification
    // -------------------------------------------------------------------------
    let wp_out = crate::wp::analyze_unit_wp(index, &unit);
    let wp_refuted_set: HashSet<(u32, u32, u32)> = wp_out
        .refuted_safe
        .iter()
        .map(|&(rid, (s0, s1))| (rid, s0, s1))
        .collect();

    // -------------------------------------------------------------------------
    // Phase 1: Directed Concolic Exploration for Numeric, Memory & Control-Flow Faults
    // -------------------------------------------------------------------------
    let mut queue = vec![
        WorldPlan::numeric_world(NumericStrategy::UpperBound, true),
        WorldPlan::numeric_world(NumericStrategy::LowerBound, true),
        WorldPlan::numeric_world(NumericStrategy::Zero, true),
        WorldPlan::numeric_world(NumericStrategy::MediumPos, false),
    ];
    let mut seen_plans: HashSet<String> = HashSet::new();
    let mut idx = 0usize;
    let mut saw_any_tainted_sink = false;
    while idx < queue.len() && idx < MAX_WORLDS_PER_FN {
        let plan = queue[idx].clone();
        idx += 1;
        let vm = run_single_world(index, host_lookup, &unit, plan.clone());
        if !vm.sink_obs.is_empty() {
            saw_any_tainted_sink = true;
        }
        let had_unknown_branch = vm
            .observed_branches
            .iter()
            .any(|b| matches!(b, ObservedBranch::UnknownPred { .. }));
        for f in vm.faults {
            if had_unknown_branch && wp_refuted_set.contains(&(f.rule_id, f.span.0, f.span.1)) {
                continue;
            }
            out.push(f);
        }
        enqueue_flipped_worlds(
            &plan,
            &vm.observed_branches,
            &mut seen_plans,
            &mut queue,
            MAX_WORLDS_PER_FN,
        );
    }

    // Replay SAT witnesses synthesized by WP/SMT through Forward Maple-MVM!
    for wp_plan in &wp_out.replay_plans {
        let mut fault_plan = wp_plan.clone();
        fault_plan.is_benign_run = false;
        let vm = run_single_world(index, host_lookup, &unit, fault_plan);
        if !vm.sink_obs.is_empty() {
            saw_any_tainted_sink = true;
        }
        out.extend(vm.faults);
    }

    // -------------------------------------------------------------------------
    // Phase 2: Paired Differential Noninterference for Injection Sinks
    // -------------------------------------------------------------------------
    // Always run the fast benign baseline (`"mapleok"`) on both branch polarities if
    // Phase 1 saw a sink OR if the unit is in an injection-heavy language with string/regex guards.
    // Also adapt the benign probe when a regex or structural validator (`FILTER_VALIDATE_EMAIL`/`URL`)
    // rejects `"mapleok"` so validated paths enter Phase 2 Differential Noninterference!
    let mut benign_map: HashMap<(u32, u32, SinkGrammar), (String, bool)> = HashMap::new();
    let mut grammars_needed: HashSet<SinkGrammar> = HashSet::new();
    let mut validator_events_from_benign: Vec<ObservedBranch> = Vec::new();
    let mut wp_sink_plans: Vec<(WorldPlan, HashSet<SinkGrammar>)> = Vec::new();
    let mut any_budget_hit = false;
    if saw_any_tainted_sink
        || !wp_out.replay_plans.is_empty()
        || matches!(
            index.lang,
            "php" | "php_only" | "python" | "javascript" | "typescript" | "java" | "csharp"
        )
    {
        let mut benign_queue = Vec::with_capacity(4);
        let mut seen_benign = HashSet::new();
        for polarity in [true, false] {
            let mut plan = WorldPlan::benign();
            plan.default_unknown_branch = polarity;
            seen_benign.insert(format!("b:{polarity}:{}", plan.string_probe));
            benign_queue.push(plan);
        }
        let mut bidx = 0usize;
        while bidx < benign_queue.len() && bidx < 6 {
            let plan = benign_queue[bidx].clone();
            bidx += 1;
            let polarity = plan.default_unknown_branch;
            let vm = run_single_world(index, host_lookup, &unit, plan.clone());
            if vm.steps >= MAX_STEPS_PER_RUN {
                any_budget_hit = true;
            }
            for obs in vm.sink_obs {
                if obs.tainted {
                    benign_map
                        .entry((obs.span.0, obs.span.1, obs.grammar))
                        .or_insert((obs.concrete_out, polarity));
                    grammars_needed.insert(obs.grammar);
                }
            }
            let adapt_events: Vec<ObservedBranch> = vm
                .observed_branches
                .into_iter()
                .filter(|e| {
                    matches!(
                        e,
                        ObservedBranch::RegexGuard { .. }
                            | ObservedBranch::ValidatorGuard { .. }
                            | ObservedBranch::StringEq { .. }
                    )
                })
                .collect();
            if !adapt_events.is_empty() {
                validator_events_from_benign.extend(adapt_events.iter().cloned());
                enqueue_flipped_worlds(
                    &plan,
                    &adapt_events,
                    &mut seen_benign,
                    &mut benign_queue,
                    6,
                );
            }
        }

        // Benign replay for each WP-synthesized multi-branch plan!
        for wp_plan in &wp_out.replay_plans {
            let mut benign_wp = wp_plan.clone();
            benign_wp.is_benign_run = true;
            benign_wp.string_probe = "mapleok".to_string();
            benign_wp.probe_label = format!("{}-benign", wp_plan.probe_label);
            let polarity = benign_wp.default_unknown_branch;
            let vm = run_single_world(index, host_lookup, &unit, benign_wp);
            if vm.steps >= MAX_STEPS_PER_RUN {
                any_budget_hit = true;
            }
            let mut plan_grammars = HashSet::new();
            for obs in vm.sink_obs {
                if obs.tainted {
                    benign_map
                        .entry((obs.span.0, obs.span.1, obs.grammar))
                        .or_insert((obs.concrete_out, polarity));
                    grammars_needed.insert(obs.grammar);
                    plan_grammars.insert(obs.grammar);
                }
            }
            if !plan_grammars.is_empty() {
                wp_sink_plans.push((wp_plan.clone(), plan_grammars));
            }
        }
    }

    if benign_map.is_empty() {
        let found_keys: HashSet<(u32, u32, u32)> = out
            .iter()
            .map(|f| (f.rule_id, f.span.0, f.span.1))
            .collect();
        for (rid, sp) in wp_out.refuted_safe {
            if !found_keys.contains(&(rid, sp.0, sp.1)) {
                certified_safe.push((rid, sp));
            }
        }
        return VmOutcome {
            findings: out,
            certified_safe,
        };
    }

    // Run grammar-derived adversarial probes (plus regex-adapted probes!) and test AST Noninterference!
    let mut proved_sinks: HashSet<(u32, u32, SinkGrammar)> = HashSet::new();
    let mut attack_reached: HashSet<(u32, u32, SinkGrammar)> = HashSet::new();
    let mut attack_differed: HashSet<(u32, u32, SinkGrammar)> = HashSet::new();
    let mut probe_queue: Vec<WorldPlan> = Vec::new();
    let mut seen_probes: HashSet<String> = HashSet::new();

    // Enqueue WP-seeded paired attack probes first so multi-branch SMT witnesses are never starved!
    for (wp_idx, (wp_plan, p_grammars)) in wp_sink_plans.iter().enumerate() {
        for &grammar in p_grammars {
            for &(label, probe) in grammar.adversarial_probes() {
                let sig = format!("wp:{wp_idx}:{label}:{probe}");
                if seen_probes.insert(sig) {
                    let mut atk = wp_plan.clone();
                    atk.is_benign_run = false;
                    atk.string_probe = probe.to_string();
                    atk.probe_label = format!("wp-{label}");
                    probe_queue.push(atk);
                }
            }
        }
    }

    let benign_str_overrides: Vec<(u32, String)> = validator_events_from_benign
        .iter()
        .filter_map(|e| match e {
            ObservedBranch::StringEq { sym_id, target } => Some((*sym_id, target.clone())),
            _ => None,
        })
        .collect();
    for grammar in grammars_needed {
        for &(label, probe) in grammar.adversarial_probes() {
            for polarity in [true, false] {
                let sig = format!("{label}:{polarity}:{probe}");
                if seen_probes.insert(sig) {
                    probe_queue.push(WorldPlan::attack_probe(label, probe, polarity));
                }
                if !benign_str_overrides.is_empty() {
                    let mut seeded = WorldPlan::attack_probe(label, probe, polarity);
                    for (sid, tgt) in &benign_str_overrides {
                        seeded.str_overrides.insert(*sid, tgt.clone());
                    }
                    let sig2 = format!("{label}:{polarity}:{probe}:streq");
                    if seen_probes.insert(sig2) {
                        probe_queue.push(seeded);
                    }
                }
            }
        }
    }
    if !validator_events_from_benign.is_empty() {
        let non_streq: Vec<ObservedBranch> = validator_events_from_benign
            .iter()
            .filter(|e| !matches!(e, ObservedBranch::StringEq { .. }))
            .cloned()
            .collect();
        if !non_streq.is_empty() {
            for polarity in [true, false] {
                let base = WorldPlan::attack_probe("validator-seed", "", polarity);
                enqueue_flipped_worlds(&base, &non_streq, &mut seen_probes, &mut probe_queue, 36);
            }
        }
    }

    let mut pidx = 0usize;
    while pidx < probe_queue.len() && pidx < 36 {
        let plan = probe_queue[pidx].clone();
        pidx += 1;
        let vm = run_single_world(index, host_lookup, &unit, plan.clone());
        if vm.steps >= MAX_STEPS_PER_RUN {
            any_budget_hit = true;
        }
        for obs in &vm.sink_obs {
            let key = (obs.span.0, obs.span.1, obs.grammar);
            if !obs.concrete_out.is_empty() {
                attack_reached.insert(key);
            }
            if proved_sinks.contains(&key) {
                continue;
            }
            if let Some((benign_out, _)) = benign_map.get(&key) {
                if benign_out != &obs.concrete_out {
                    attack_differed.insert(key);
                }
                if let Some(witness) =
                    check_noninterference(obs.grammar, benign_out, &obs.concrete_out)
                {
                    proved_sinks.insert(key);
                    out.push(VmFinding {
                        rule_id: obs.grammar.rule_id(),
                        span: obs.span,
                        witness: format!(
                            "probe `{}` = `{}` -> {}",
                            plan.probe_label, plan.string_probe, witness.reason
                        ),
                        message: witness.to_string(),
                    });
                }
            }
        }
        // Enqueue regex/validator/string-eq-adapted probes if a guard rejected the default probe!
        let adapt_events: Vec<ObservedBranch> = vm
            .observed_branches
            .into_iter()
            .filter(|e| {
                matches!(
                    e,
                    ObservedBranch::RegexGuard { .. }
                        | ObservedBranch::ValidatorGuard { .. }
                        | ObservedBranch::StringEq { .. }
                )
            })
            .collect();
        if !adapt_events.is_empty() {
            enqueue_flipped_worlds(&plan, &adapt_events, &mut seen_probes, &mut probe_queue, 36);
        }
    }

    // Dual-Oracle Certification: only certify `(rule_id, span)` structurally safe when
    // ALL adversarial probes ran cleanly without budget exhaustion AND produced the
    // EXACT same concrete string as the benign baseline (`benign_out == attack_out` —
    // mathematically zero attacker influence, e.g., `$t += 0`, `(int)$t`, constant overwrite).
    if !any_budget_hit {
        for &(s0, s1, grammar) in benign_map.keys() {
            let key = (s0, s1, grammar);
            if attack_reached.contains(&key)
                && !proved_sinks.contains(&key)
                && !attack_differed.contains(&key)
            {
                certified_safe.push((grammar.rule_id(), (s0, s1)));
            }
        }
    }

    // Merge formally UNSAT-refuted sites from WP/SMT (concrete MVM witnesses ALWAYS take precedence!).
    let found_keys: HashSet<(u32, u32, u32)> = out
        .iter()
        .map(|f| (f.rule_id, f.span.0, f.span.1))
        .collect();
    for (rid, sp) in wp_out.refuted_safe {
        if !found_keys.contains(&(rid, sp.0, sp.1)) {
            certified_safe.push((rid, sp));
        }
    }

    VmOutcome {
        findings: out,
        certified_safe,
    }
}

// =============================================================================
// Helper Functions
// =============================================================================

pub(crate) fn extract_callee_info(callee: &HirExpr) -> (String, String, Option<&HirExpr>) {
    match callee {
        HirExpr::Ident { name, .. } => (name.clone(), name.clone(), None),
        HirExpr::Deref { expr, .. } => extract_callee_info(expr),
        HirExpr::Field { base, field, .. } => {
            let b = canonical_expr_key(base);
            let full = if b.is_empty() {
                field.clone()
            } else {
                format!("{b}.{field}")
            };
            (full, field.clone(), Some(base.as_ref()))
        }
        _ => (String::new(), String::new(), None),
    }
}

pub(crate) fn canonical_expr_key(expr: &HirExpr) -> String {
    match expr {
        HirExpr::Ident { name, .. } => name.clone(),
        HirExpr::Field { base, field, .. } => {
            let b = canonical_expr_key(base);
            if b.is_empty() {
                field.clone()
            } else {
                format!("{b}.{field}")
            }
        }
        HirExpr::Lit { value, .. } => match value {
            HirLiteral::Int(n) => n.to_string(),
            HirLiteral::Bool(b) => b.to_string(),
            HirLiteral::Str(s) => s.clone(),
            _ => String::new(),
        },
        HirExpr::Call { callee, .. } => format!("{}()", canonical_expr_key(callee)),
        HirExpr::Binary {
            op, left, right, ..
        } => format!(
            "({}{op:?}{})",
            canonical_expr_key(left),
            canonical_expr_key(right)
        ),
        HirExpr::Unary { op, operand, .. } => format!("{op:?}({})", canonical_expr_key(operand)),
        _ => String::new(),
    }
}

pub(crate) fn eval_well_known_static_field(base: &str, field: &str) -> Option<CVal> {
    let blow = base.to_ascii_lowercase();
    match (blow.as_str(), field) {
        ("integer" | "int" | "int32", "MAX_VALUE" | "MaxValue") => {
            Some(CVal::int_val(i32::MAX as i128, NumType::I32))
        }
        ("integer" | "int" | "int32", "MIN_VALUE" | "MinValue") => {
            Some(CVal::int_val(i32::MIN as i128, NumType::I32))
        }
        ("short" | "int16", "MAX_VALUE" | "MaxValue") => {
            Some(CVal::int_val(i16::MAX as i128, NumType::I16))
        }
        ("short" | "int16", "MIN_VALUE" | "MinValue") => {
            Some(CVal::int_val(i16::MIN as i128, NumType::I16))
        }
        ("byte" | "sbyte", "MAX_VALUE" | "MaxValue") => {
            Some(CVal::int_val(i8::MAX as i128, NumType::I8))
        }
        ("byte" | "sbyte", "MIN_VALUE" | "MinValue") => {
            Some(CVal::int_val(i8::MIN as i128, NumType::I8))
        }
        ("long" | "int64", "MAX_VALUE" | "MaxValue") => {
            Some(CVal::int_val(i64::MAX as i128, NumType::I64))
        }
        ("long" | "int64", "MIN_VALUE" | "MinValue") => {
            Some(CVal::int_val(i64::MIN as i128, NumType::I64))
        }
        ("uint" | "uint32", "MaxValue") => Some(CVal::int_val(u32::MAX as i128, NumType::U32)),
        ("ulong" | "uint64", "MaxValue") => Some(CVal::int_val(u64::MAX as i128, NumType::U64)),
        ("ushort" | "uint16", "MaxValue") => Some(CVal::int_val(u16::MAX as i128, NumType::U16)),
        ("double", "MaxValue" | "MAX_VALUE") => Some(CVal::float_val(f64::MAX, NumType::F64)),
        ("double", "MinValue" | "MIN_VALUE") => Some(CVal::float_val(f64::MIN, NumType::F64)),
        ("float" | "single", "MaxValue" | "MAX_VALUE") => {
            Some(CVal::float_val(f32::MAX as f64, NumType::F32))
        }
        _ => None,
    }
}

pub(crate) fn is_source_field(base: &str, field: &str) -> bool {
    let blow = base.to_ascii_lowercase();
    let flow = field.to_ascii_lowercase();
    if matches!(
        blow.as_str(),
        "request" | "req" | "ctx" | "context" | "httpcontext"
    ) && matches!(
        flow.as_str(),
        "querystring" | "query" | "form" | "params" | "body" | "headers" | "cookies" | "args"
    ) {
        return true;
    }
    false
}

pub(crate) fn parse_stack_array_decl(ty: &str, index: &FileIndex<'_>) -> Option<i128> {
    let open = ty.find('[')?;
    let close = ty[open + 1..].find(']')? + open + 1;
    let inner = ty[open + 1..close].trim();
    if inner.is_empty() {
        return None;
    }
    let resolved = index.resolve_define(inner);
    if let Ok(n) = resolved.parse::<i128>() {
        return Some(n);
    }
    if let Some(cv) = index.immutable_globals.get(resolved) {
        return cv.as_int().map(|(v, _)| v);
    }
    None
}

/// Lightweight concrete probe result for Phase B bi-abductive summary extraction.
pub(crate) struct SummaryProbeResult {
    pub(crate) ret: CVal,
    pub(crate) threw: bool,
    pub(crate) had_unknown_branch: bool,
    pub(crate) sink_obs: Vec<(SinkGrammar, String, (u32, u32))>,
}

/// Runs ONE strictly step-bounded concrete MVM world on `func` with caller-supplied parameter values.
pub(crate) fn run_summary_probe_world<'a>(
    index: &'a FileIndex<'a>,
    host_lookup: Option<HostContextLookup<'a>>,
    func: &'a HirFn,
    param_args: Vec<CVal>,
    default_unknown_branch: bool,
    step_limit: usize,
) -> SummaryProbeResult {
    let mut plan = WorldPlan::benign();
    plan.default_unknown_branch = default_unknown_branch;
    let mut vm = Vm::new(index, host_lookup, plan);
    vm.step_limit = step_limit;
    let (ret, threw) = vm.exec_fn_with_throw(func, param_args, None);
    let had_unknown_branch = vm
        .observed_branches
        .iter()
        .any(|b| matches!(b, ObservedBranch::UnknownPred { .. }));
    let sink_obs = vm
        .sink_obs
        .into_iter()
        .map(|o| (o.grammar, o.concrete_out, o.span))
        .collect();
    SummaryProbeResult {
        ret,
        threw,
        had_unknown_branch,
        sink_obs,
    }
}

/// Element byte size of the pointed-to/array element type (strips `*` and `[...]`).
pub(crate) fn elem_bytes_from_type(ty: &str, lang: &str) -> i128 {
    let base = ty
        .split('[')
        .next()
        .unwrap_or(ty)
        .replace('*', "")
        .trim()
        .to_string();
    exact_primitive_sizeof(&base, lang).unwrap_or(1)
}

/// Returns the exact byte size of known primitive C/C++/Java/C# scalar types for `sizeof(T)`.
/// Returns `None` for unknown user-defined structs/typedefs so `sizeof(Struct) - k` never
/// produces a spurious underflow.
pub(crate) fn exact_primitive_sizeof(ty: &str, lang: &str) -> Option<i128> {
    let low = ty.trim().to_ascii_lowercase();
    if low.contains('*') {
        return Some(8);
    }
    if low.contains("wchar_t") {
        Some(4)
    } else if low.contains("double") || low.contains("int64") || low.contains("long long") {
        Some(8)
    } else if low == "int"
        || low == "unsigned int"
        || low == "signed int"
        || low == "int32_t"
        || low == "uint32_t"
        || low == "float"
        || low == "long"
    {
        Some(4)
    } else if low == "short" || low == "unsigned short" || low == "int16_t" || low == "uint16_t" {
        Some(2)
    } else if low == "char"
        || low == "unsigned char"
        || low == "signed char"
        || low == "int8_t"
        || low == "uint8_t"
        || low == "byte"
        || low == "bool"
    {
        if low == "char" && matches!(lang, "java" | "csharp") {
            Some(2)
        } else {
            Some(1)
        }
    } else {
        None
    }
}

/// Collects all identifiers assigned anywhere in `stmts` (including inside `AssignExpr`,
/// `for` comma-initializers, `&var` address-of out-params, and ALL-CAPS C macro calls like
/// `QTAILQ_FOREACH(rom, ...)` or kernel lock macros like `spin_lock_irqsave(&lock, flags)`).
pub(crate) fn collect_assigned_and_macro_args(stmts: &[HirStmt], out: &mut HashSet<String>) {
    collect_assigned_names(stmts, out);
    for stmt in stmts {
        collect_expr_mutations_in_stmt(stmt, out);
    }
}

fn collect_expr_mutations_in_stmt(stmt: &HirStmt, out: &mut HashSet<String>) {
    match stmt {
        HirStmt::VarDecl { init: Some(e), .. } => {
            collect_expr_mutations(e, out);
        }
        HirStmt::Assign { value, .. } | HirStmt::Expr { expr: value, .. } => {
            collect_expr_mutations(value, out);
        }
        HirStmt::If {
            cond,
            then_body,
            else_body,
            ..
        } => {
            collect_expr_mutations(cond, out);
            for s in then_body {
                collect_expr_mutations_in_stmt(s, out);
            }
            for s in else_body {
                collect_expr_mutations_in_stmt(s, out);
            }
        }
        HirStmt::Switch {
            scrutinee,
            arms,
            default,
            ..
        } => {
            collect_expr_mutations(scrutinee, out);
            for a in arms {
                for s in &a.body {
                    collect_expr_mutations_in_stmt(s, out);
                }
            }
            for s in default {
                collect_expr_mutations_in_stmt(s, out);
            }
        }
        HirStmt::Loop {
            init,
            cond,
            update,
            body,
            ..
        } => {
            if let Some(s) = init {
                collect_expr_mutations_in_stmt(s, out);
            }
            if let Some(e) = cond {
                collect_expr_mutations(e, out);
            }
            if let Some(s) = update {
                collect_expr_mutations_in_stmt(s, out);
            }
            for s in body {
                collect_expr_mutations_in_stmt(s, out);
            }
        }
        HirStmt::Try {
            body,
            catches,
            finally,
            ..
        } => {
            for s in body {
                collect_expr_mutations_in_stmt(s, out);
            }
            for c in catches {
                for s in &c.body {
                    collect_expr_mutations_in_stmt(s, out);
                }
            }
            for s in finally {
                collect_expr_mutations_in_stmt(s, out);
            }
        }
        HirStmt::Block { stmts, .. } => {
            for s in stmts {
                collect_expr_mutations_in_stmt(s, out);
            }
        }
        HirStmt::Return { value, .. } | HirStmt::Throw { value, .. } => {
            if let Some(e) = value {
                collect_expr_mutations(e, out);
            }
        }
        _ => {}
    }
}

fn collect_expr_mutations(expr: &HirExpr, out: &mut HashSet<String>) {
    match expr {
        HirExpr::AssignExpr { target, value, .. } => {
            collect_target_names(target, out);
            collect_expr_mutations(value, out);
        }
        HirExpr::AddressOf { expr: inner, .. } => {
            if let HirExpr::Ident { name, .. } = inner.as_ref() {
                out.insert(name.clone());
            }
            collect_expr_mutations(inner, out);
        }
        HirExpr::Call { callee, args, .. } => {
            let (_, m, _) = extract_callee_info(callee);
            let looks_like_c_macro_or_out = m.contains("foreach")
                || m.contains("FOREACH")
                || m.contains("for_each")
                || m.contains("irqsave")
                || m.contains("va_start")
                || (!m.is_empty() && m.bytes().all(|b| b.is_ascii_uppercase() || b == b'_'));
            if looks_like_c_macro_or_out {
                for a in args {
                    if let HirExpr::Ident { name, .. } = &a.value {
                        out.insert(name.clone());
                    }
                }
            }
            collect_expr_mutations(callee, out);
            for a in args {
                collect_expr_mutations(&a.value, out);
            }
        }
        HirExpr::Binary { left, right, .. } => {
            collect_expr_mutations(left, out);
            collect_expr_mutations(right, out);
        }
        HirExpr::Unary { operand, .. }
        | HirExpr::Cast { expr: operand, .. }
        | HirExpr::Deref { expr: operand, .. } => {
            collect_expr_mutations(operand, out);
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            collect_expr_mutations(cond, out);
            collect_expr_mutations(then_expr, out);
            collect_expr_mutations(else_expr, out);
        }
        HirExpr::Field { base, .. } => collect_expr_mutations(base, out),
        HirExpr::Index { base, index, .. } => {
            collect_expr_mutations(base, out);
            collect_expr_mutations(index, out);
        }
        _ => {}
    }
}

/// Extracts the element byte size if an allocation expression has the form `N * sizeof(T)`
/// or `sizeof(T) * N`.
pub(crate) fn extract_sizeof_factor(expr: &HirExpr, lang: &str) -> Option<i128> {
    if let HirExpr::Call { callee, args, .. } = expr {
        let (_, m, _) = extract_callee_info(callee);
        if m.eq_ignore_ascii_case("sizeof") {
            let key = args
                .first()
                .map(|a| canonical_expr_key(&a.value))
                .unwrap_or_default();
            return Some(elem_bytes_from_type(&key, lang));
        }
    }
    if let HirExpr::Binary {
        op: BinOp::Mul,
        left,
        right,
        ..
    } = expr
    {
        return extract_sizeof_factor(left, lang).or_else(|| extract_sizeof_factor(right, lang));
    }
    None
}

fn eval_int_cmp(op: BinOp, l: i128, r: i128) -> bool {
    match op {
        BinOp::Eq => l == r,
        BinOp::Ne => l != r,
        BinOp::Lt => l < r,
        BinOp::Le => l <= r,
        BinOp::Gt => l > r,
        BinOp::Ge => l >= r,
        _ => false,
    }
}

fn compute_flip_value(op: BinOp, rhs: i128, current_result: bool) -> i128 {
    match (op, current_result) {
        (BinOp::Eq, true) => rhs.saturating_add(1),
        (BinOp::Eq, false) => rhs,
        (BinOp::Ne, true) => rhs,
        (BinOp::Ne, false) => rhs.saturating_add(1),
        (BinOp::Lt, true) => rhs,
        (BinOp::Lt, false) => rhs.saturating_sub(1),
        (BinOp::Le, true) => rhs.saturating_add(1),
        (BinOp::Le, false) => rhs,
        (BinOp::Gt, true) => rhs,
        (BinOp::Gt, false) => rhs.saturating_add(1),
        (BinOp::Ge, true) => rhs.saturating_sub(1),
        (BinOp::Ge, false) => rhs,
        _ => rhs,
    }
}

fn values_equal(lv: &CVal, rv: &CVal) -> Option<bool> {
    match (&lv.concrete, &rv.concrete) {
        (Concrete::Null, Concrete::Null) => Some(true),
        (Concrete::Null, Concrete::Ptr { .. } | Concrete::Obj(_) | Concrete::Str(_))
        | (Concrete::Ptr { .. } | Concrete::Obj(_) | Concrete::Str(_), Concrete::Null) => {
            Some(false)
        }
        (Concrete::Bool(a), Concrete::Bool(b)) => Some(a == b),
        (Concrete::Str(a), Concrete::Str(b)) => Some(a == b),
        (Concrete::Int { val, .. }, Concrete::Str(s))
        | (Concrete::Str(s), Concrete::Int { val, .. })
            if s.chars().count() == 1 =>
        {
            Some(*val == s.chars().next().unwrap_or('\0') as i128)
        }
        _ => {
            if let (Some((a, _)), Some((b, _))) = (lv.as_int(), rv.as_int()) {
                Some(a == b)
            } else {
                None
            }
        }
    }
}

fn eval_binary_bool(op: BinOp, lv: &CVal, rv: &CVal) -> Option<bool> {
    match op {
        BinOp::Eq => values_equal(lv, rv),
        BinOp::Ne => values_equal(lv, rv).map(|b| !b),
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            if let (Some((a, _)), Some((b, _))) = (lv.as_int(), rv.as_int()) {
                return Some(eval_int_cmp(op, a, b));
            }
            if let (Concrete::Float { val: a, .. }, Concrete::Float { val: b, .. }) =
                (&lv.concrete, &rv.concrete)
            {
                return Some(match op {
                    BinOp::Lt => a < b,
                    BinOp::Le => a <= b,
                    BinOp::Gt => a > b,
                    BinOp::Ge => a >= b,
                    _ => false,
                });
            }
            None
        }
        _ => None,
    }
}

/// PHP numeric coercion for arithmetic operators (`+`, `-`, `*`, `/`, `+=`):
/// strings coerce to their leading numeric value (or `0`), preserving `tainted` provenance
/// so Differential Noninterference can certify `benign_out == attack_out` safe!
fn coerce_php_numeric(v: CVal) -> CVal {
    if let Concrete::Str(ref s) = v.concrete {
        let mut out = if s.contains('.') || s.contains('e') || s.contains('E') {
            CVal::float_val(parse_leading_float(s), NumType::F64)
        } else {
            CVal::int_val(parse_leading_int(s), NumType::I64)
        };
        out.tainted = v.tainted;
        out
    } else {
        v
    }
}

fn parse_leading_int(s: &str) -> i128 {
    let trimmed = s.trim_start();
    let mut end = 0usize;
    let bytes = trimmed.as_bytes();
    if end < bytes.len() && matches!(bytes[end], b'+' | b'-') {
        end += 1;
    }
    while end < bytes.len() && bytes[end].is_ascii_digit() {
        end += 1;
    }
    trimmed[..end].parse::<i128>().unwrap_or(0)
}

fn parse_leading_float(s: &str) -> f64 {
    let trimmed = s.trim_start();
    let mut end = 0usize;
    let bytes = trimmed.as_bytes();
    if end < bytes.len() && matches!(bytes[end], b'+' | b'-') {
        end += 1;
    }
    let mut saw_dot = false;
    while end < bytes.len() {
        if bytes[end].is_ascii_digit() {
            end += 1;
        } else if bytes[end] == b'.' && !saw_dot {
            saw_dot = true;
            end += 1;
        } else {
            break;
        }
    }
    trimmed[..end].parse::<f64>().unwrap_or(0.0)
}

/// Evaluates universal math intrinsics (`abs`, `labs`, `llabs`, `fabs`, `sqrt`, `min`, `max`).
fn eval_math_intrinsic(mlow: &str, args: &[CVal]) -> Option<CVal> {
    match mlow {
        "abs" | "labs" | "llabs" | "fabs" | "fabsf" => {
            let a0 = args.first()?;
            match a0.concrete {
                Concrete::Int { val, ty } => {
                    let mut out = CVal::int_val(val.saturating_abs(), ty);
                    out.tainted = a0.tainted;
                    Some(out)
                }
                Concrete::Float { val, ty } => {
                    let mut out = CVal::float_val(val.abs(), ty);
                    out.tainted = a0.tainted;
                    Some(out)
                }
                _ => None,
            }
        }
        "sqrt" | "sqrtf" => {
            let a0 = args.first()?;
            let f = match a0.concrete {
                Concrete::Float { val, .. } => val,
                Concrete::Int { val, .. } => val as f64,
                _ => return None,
            };
            if f >= 0.0 {
                let mut out = CVal::float_val(f.sqrt(), NumType::F64);
                out.tainted = a0.tainted;
                Some(out)
            } else {
                None
            }
        }
        "min" | "max" => {
            let (Some((a, ta)), Some((b, tb))) = (args.first()?.as_int(), args.get(1)?.as_int())
            else {
                return None;
            };
            let res = if mlow == "min" { a.min(b) } else { a.max(b) };
            Some(CVal::int_val(res, NumType::promote_binary(ta, tb)))
        }
        _ => None,
    }
}
