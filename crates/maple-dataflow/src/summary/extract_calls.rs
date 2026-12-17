//! Call-site transfer, pointer-buffer taint propagation, numeric parser modeling,
//! allocator inference, and sanitizer/transform evaluation for [`FnExtractor`].

use crate::charset;
use maple_abi::MapleCharSet128;
use maple_lower::catalog;

use maple_ir::{AllocKind, Callee, LocalId, Operand, Place};

use super::compose::{StringTransform, split_qualified_callee};
use super::env::AbsEnv;
use super::extract::FnExtractor;
use super::helpers::{
    apply_transform_to_effect, build_replace_transform, deallocator_kind, effect_param_idx,
    extract_alloc_capacity, is_collection_capacity_ctor, parse_scanf_numeric_type,
    resolve_numeric_parser_range, tainted_from_mask,
};
use super::{NumRangeEffect, ValueEffect};

pub(super) struct CallInfo {
    pub(super) full_callee: String,
    pub(super) method_leaf: String,
    pub(super) recv_expr_lower: Option<String>,
    pub(super) recv_type_lower: Option<String>,
    pub(super) recv_class_hint: Option<String>,
    pub(super) resolve_name: Option<String>,
}

pub(super) struct CallSite<'a> {
    pub(super) callee: &'a Callee,
    pub(super) args: &'a [Operand],
    pub(super) arg_effects: &'a [ValueEffect],
    pub(super) span: (u32, u32),
}

impl<'a> FnExtractor<'a> {
    pub(super) fn transfer_call(
        &mut self,
        dest: Option<LocalId>,
        callee: &Callee,
        args: &[Operand],
        is_new: bool,
        env: &mut AbsEnv,
        span: (u32, u32),
    ) {
        let arg_effects: Vec<ValueEffect> = args
            .iter()
            .map(|a| self.eval_operand(a, env, span))
            .collect();

        let call_info = self.analyze_callee(callee, env);

        if let Some(d) = dest {
            env.param_scales.remove(&d);
            env.addr_of.remove(&d);
            env.addr_of.retain(|_, p| !p.addr_depends_on_local(d));
            env.ptr_base.remove(&d);
            env.fn_refs.remove(&d);
            env.local_objs.remove(&d);
            env.local_transforms.remove(&d);
            env.local_num_ranges.remove(&d);
            env.cond_flags.remove(&d);
        }

        // Record callee edge for call graph construction.
        if let Some(ref cname) = call_info.resolve_name {
            let edge = (cname.clone(), call_info.recv_class_hint.clone());
            if !self.direct_callees.contains(&edge) {
                self.direct_callees.push(edge);
            }
        }

        // 0. Collection initial-capacity constructors (`new ArrayList(p)`, `new HashMap(p)`, ...).
        if is_new {
            let ctor_cls = call_info
                .recv_class_hint
                .as_deref()
                .unwrap_or(&call_info.method_leaf);
            if is_collection_capacity_ctor(ctor_cls)
                && let Some(cap_eff) = arg_effects.first()
            {
                self.check_alloc_size_fault(cap_eff, env, span);
            }
        }

        // 1. External numeric parsers & random generators (`Byte.parseByte`, `Integer.parseInt`,
        //    C# `T.Parse`, `Convert.To*`, `atoi`/`atol`/`strtol`, `Scanner.next*`, `Random.nextInt/Next`).
        if let Some(nr) = resolve_numeric_parser_range(
            self.module.language,
            &call_info.method_leaf,
            &call_info.full_callee,
            call_info.recv_class_hint.as_deref(),
            &arg_effects,
        ) {
            if let Some(d) = dest {
                let eff = if !nr.external && nr.lo == nr.hi && nr.ty.is_int() {
                    ValueEffect::ConstInt(nr.lo, nr.ty.clone())
                } else {
                    ValueEffect::Unknown
                };
                env.local_num_ranges.insert(d, nr);
                if d.index() < env.locals.len() {
                    env.locals[d.index()] = eff;
                }
            }
            return;
        }

        // 2. OS / language process-boundary input sources (`getenv`, `Console.ReadLine`, `fgets`, `scanf`, `recv`, ...).
        let recv_is_req = self.callee_recv_is_request_param(callee);
        if let Some(src_mask) = catalog::lookup_os_io_source(
            self.module.language,
            &call_info.full_callee,
            &call_info.method_leaf,
            recv_is_req,
        ) {
            let tainted = tainted_from_mask(src_mask);
            self.apply_out_buffer_source(
                &call_info.method_leaf,
                args,
                &arg_effects,
                &tainted,
                env,
                span,
            );
            let leaf_low = call_info.method_leaf.to_ascii_lowercase();
            let returns_byte_count = matches!(self.module.language, "c" | "cpp")
                && matches!(
                    leaf_low.as_str(),
                    "recv" | "recvfrom" | "recvmsg" | "read" | "fread" | "scanf" | "fscanf"
                );
            if let Some(d) = dest
                && d.index() < env.locals.len()
            {
                env.locals[d.index()] = if returns_byte_count {
                    ValueEffect::Unknown
                } else {
                    tainted
                };
            }
            return;
        }

        // 3. Boundary sinks (`system`, `execl`, `execv`, `popen`, `fopen`, `open`, `executeQuery`, ...).
        let site = CallSite {
            callee,
            args,
            arg_effects: &arg_effects,
            span,
        };
        self.check_call_sinks(&call_info, &site, env);

        // 4. Deallocators (`free`, `delete`, `delete[]`).
        if let Some(free_kind) = deallocator_kind(self.module.language, &call_info.method_leaf) {
            if let Some(first_eff) = arg_effects.first()
                && let Some(p_idx) = effect_param_idx(first_eff)
            {
                self.record_param_free(p_idx, free_kind, span);
            }
            return;
        }

        // 5. C/C++ heap allocators (`malloc`, `calloc`, `realloc`, `strdup`).
        if let Some(alloc_eff) =
            self.eval_allocator_call(&call_info.method_leaf, args, &arg_effects, env, span)
        {
            if let Some(d) = dest
                && d.index() < env.locals.len()
            {
                env.locals[d.index()] = alloc_eff;
            }
            return;
        }

        // 6. ISO C buffer-copy / format / sscanf propagators (`strcpy`, `strncpy`, `strcat`,
        //    `strncat`, `memcpy`, `sprintf`, `snprintf`, `sscanf`).
        if self.apply_buffer_copy_call(&call_info.method_leaf, &site, env) {
            if let Some(d) = dest
                && d.index() < env.locals.len()
                && let Some(first) = arg_effects.first()
                && !call_info.method_leaf.eq_ignore_ascii_case("sscanf")
            {
                env.locals[d.index()] = first.clone();
            }
            return;
        }

        // 7. Stdlib sanitizers and generic string-replacement / regex-strip transforms.
        if let Some((san_eff, xforms)) = self.eval_sanitizer_or_transform(&call_info, &site, env) {
            if let Some(d) = dest {
                if d.index() < env.locals.len() {
                    env.locals[d.index()] = san_eff;
                }
                if !xforms.is_empty() {
                    env.local_transforms.insert(d, xforms);
                }
            }
            return;
        }

        // 8. Compose resolved user-defined callee summary (intra-file AND cross-file!).
        if let Some(ws) = self.ws
            && let Some(ref cname) = call_info.resolve_name
        {
            let resolved_key = if is_new {
                call_info
                    .recv_class_hint
                    .as_deref()
                    .and_then(|cls| ws.resolve_ctor(self.module.file_id, cls, self.modules))
                    .or_else(|| {
                        ws.resolve_call(
                            self.module.file_id,
                            self.func.class_name.as_deref(),
                            call_info.recv_class_hint.as_deref(),
                            cname,
                            self.modules,
                        )
                    })
            } else {
                ws.resolve_call(
                    self.module.file_id,
                    self.func.class_name.as_deref(),
                    call_info.recv_class_hint.as_deref(),
                    cname,
                    self.modules,
                )
            };

            if let Some(target_key) = resolved_key
                && let Some(callee_sum) = ws.get(target_key)
            {
                self.compose_callee_summary(callee_sum, dest, &site, env);
                return;
            }
        }

        // 9. Indirect invocation on a freshly allocated object (PHP `(new Class)(args)` / `__invoke`).
        if let Callee::Indirect(op) = callee
            && let Some(oid) = self.operand_obj_id(op, env)
            && matches!(
                self.eval_operand_readonly(op, env),
                ValueEffect::Alloc {
                    kind: AllocKind::Object,
                    ..
                }
            )
        {
            if let Some(cls) = env.obj_class.get(&oid).cloned()
                && let Some(ws) = self.ws
            {
                let invoke_key = ws
                    .resolve_call(
                        self.module.file_id,
                        self.func.class_name.as_deref(),
                        Some(&cls),
                        "__invoke",
                        self.modules,
                    )
                    .or_else(|| {
                        ws.resolve_call(
                            self.module.file_id,
                            self.func.class_name.as_deref(),
                            Some(&cls),
                            "__call__",
                            self.modules,
                        )
                    });
                if let Some(k) = invoke_key
                    && let Some(callee_sum) = ws.get(k)
                {
                    let method_callee = Callee::Method {
                        receiver: op.clone(),
                        method: callee_sum.name.clone(),
                    };
                    let msite = CallSite {
                        callee: &method_callee,
                        args,
                        arg_effects: &arg_effects,
                        span,
                    };
                    self.compose_callee_summary(callee_sum, dest, &msite, env);
                    return;
                }
                if !args.is_empty()
                    && let Some(ctor_key) = ws.resolve_ctor(self.module.file_id, &cls, self.modules)
                    && let Some(ctor_sum) = ws.get(ctor_key)
                {
                    let ctor_callee = Callee::Method {
                        receiver: op.clone(),
                        method: ctor_sum.name.clone(),
                    };
                    let csite = CallSite {
                        callee: &ctor_callee,
                        args,
                        arg_effects: &arg_effects,
                        span,
                    };
                    self.compose_callee_summary(ctor_sum, None, &csite, env);
                }
            }
            let obj_eff = self.eval_operand_readonly(op, env);
            if let Some(d) = dest {
                env.local_objs.insert(d, oid);
                if d.index() < env.locals.len() {
                    env.locals[d.index()] = obj_eff;
                }
            }
            return;
        }

        // 10. Pure string-view passthrough methods (`trim`, `toLowerCase`, `to_string`, `clone`, ...)
        //     and filesystem path builders/canonicalizers.
        let leaf_low = call_info.method_leaf.to_ascii_lowercase();
        let full_low = call_info.full_callee.to_ascii_lowercase();
        if catalog::is_string_view_passthrough(&leaf_low)
            || matches!(
                leaf_low.as_str(),
                "canonicalize" | "realpath" | "abspath" | "normpath" | "getcanonicalpath"
            )
            || (leaf_low == "new" && full_low.replace("::", ".").ends_with("path.new"))
        {
            let passthrough = match callee {
                Callee::Method { receiver, .. } if arg_effects.is_empty() => {
                    self.eval_operand(receiver, env, span)
                }
                _ => arg_effects.first().cloned().unwrap_or(ValueEffect::Unknown),
            };
            if let Some(d) = dest
                && d.index() < env.locals.len()
            {
                env.locals[d.index()] = passthrough;
            }
            return;
        }
        if leaf_low == "join"
            && let Callee::Method { receiver, .. } = callee
        {
            let recv_eff = self.eval_operand(receiver, env, span);
            let combined = if effect_param_idx(&recv_eff).is_some() {
                recv_eff
            } else {
                arg_effects.first().cloned().unwrap_or(recv_eff)
            };
            if let Some(d) = dest
                && d.index() < env.locals.len()
            {
                env.locals[d.index()] = combined;
            }
            return;
        }

        if let Some(d) = dest
            && d.index() < env.locals.len()
        {
            env.locals[d.index()] = ValueEffect::Unknown;
        }
    }

    fn analyze_callee(&self, callee: &Callee, env: &AbsEnv) -> CallInfo {
        match callee {
            Callee::Direct(name) => {
                let effective = env
                    .global_fn_refs
                    .get(name)
                    .map_or(name.as_str(), String::as_str);
                let (_, leaf) = split_qualified_callee(effective);
                CallInfo {
                    full_callee: effective.to_string(),
                    method_leaf: leaf.to_string(),
                    recv_expr_lower: None,
                    recv_type_lower: None,
                    recv_class_hint: None,
                    resolve_name: Some(effective.to_string()),
                }
            }
            Callee::Method { receiver, method } => {
                let recv_path = self.operand_expr_path(receiver);
                let recv_cls = self.receiver_class_hint(receiver, env);
                let full_callee = match &recv_path {
                    Some(p) => format!("{p}.{method}"),
                    None => match &recv_cls {
                        Some(c) => format!("{c}.{method}"),
                        None => method.clone(),
                    },
                };
                CallInfo {
                    full_callee,
                    method_leaf: method.clone(),
                    recv_expr_lower: recv_path.map(|s| s.to_ascii_lowercase()),
                    recv_type_lower: recv_cls.as_ref().map(|s| s.to_ascii_lowercase()),
                    recv_class_hint: recv_cls,
                    resolve_name: Some(method.clone()),
                }
            }
            Callee::Indirect(op) => {
                let resolved_fn = match op {
                    Operand::FnRef(name) => Some(name.clone()),
                    Operand::Copy(Place::Local(loc)) => env.fn_refs.get(loc).cloned(),
                    Operand::Copy(Place::Global(gid)) => {
                        let gname = &self.module.globals[gid.index()].name;
                        env.global_fn_refs.get(gname).cloned()
                    }
                    _ => None,
                };
                if let Some(name) = resolved_fn {
                    let (_, leaf) = split_qualified_callee(&name);
                    CallInfo {
                        full_callee: name.clone(),
                        method_leaf: leaf.to_string(),
                        recv_expr_lower: None,
                        recv_type_lower: None,
                        recv_class_hint: None,
                        resolve_name: Some(name),
                    }
                } else {
                    CallInfo {
                        full_callee: String::new(),
                        method_leaf: String::new(),
                        recv_expr_lower: None,
                        recv_type_lower: None,
                        recv_class_hint: None,
                        resolve_name: None,
                    }
                }
            }
        }
    }

    pub(super) fn apply_out_arg_write(
        &mut self,
        arg_op: &Operand,
        eff: ValueEffect,
        env: &mut AbsEnv,
        span: (u32, u32),
    ) {
        let Operand::Copy(place) = arg_op else {
            return;
        };
        match place {
            Place::Local(loc) => {
                if let Some(target) = env.addr_of.get(loc).cloned() {
                    self.write_place(&target, eff, None, env, span);
                    return;
                }
                if loc.index() < env.locals.len() {
                    env.locals[loc.index()] = eff.clone();
                }
                if let Some(&p_idx) = self.local_to_param.get(loc) {
                    env.written_deref_params.insert(p_idx);
                    env.param_deref.insert(p_idx, eff.clone());
                    self.record_out_param_write(p_idx, eff, span);
                }
            }
            Place::Deref(inner) => {
                if let Some(p_idx) = self.place_as_param(inner, env) {
                    env.written_deref_params.insert(p_idx);
                    env.param_deref.insert(p_idx, eff.clone());
                    self.record_out_param_write(p_idx, eff, span);
                } else {
                    self.write_place(inner, eff, None, env, span);
                }
            }
            other => {
                self.write_place(other, eff, None, env, span);
            }
        }
    }

    /// Propagates a buffer-content write (`recv`, `fgets`, `strcpy`, `sprintf`, etc.) onto
    /// BOTH `arg_op` AND every underlying pointer/buffer base tracked via `ptr_base` / `addr_of`
    /// (e.g., `(char *)(data + dataLen)` or `&buf[offset]`), recording `OutParamWrite` if rooted
    /// at a function parameter and updating each pointer local so `return data;` / `global = data;`
    /// observes the written effect.
    pub(super) fn apply_buffer_write(
        &mut self,
        arg_op: &Operand,
        eff: ValueEffect,
        env: &mut AbsEnv,
        span: (u32, u32),
    ) {
        let Operand::Copy(place) = arg_op else {
            return;
        };
        let mut cur = place.clone();
        for _ in 0..8 {
            match &cur {
                Place::Local(loc) => {
                    let loc = *loc;
                    if let Some(addr_target) = env.addr_of.get(&loc).cloned() {
                        cur = match addr_target {
                            Place::Index { base, .. } => *base,
                            other => other,
                        };
                        continue;
                    }
                    if loc.index() < env.locals.len() {
                        env.locals[loc.index()] = env.locals[loc.index()].join(&eff);
                    }
                    if let Some(&p_idx) = self.local_to_param.get(&loc) {
                        env.written_deref_params.insert(p_idx);
                        env.param_deref.insert(p_idx, eff.clone());
                        self.record_out_param_write(p_idx, eff.clone(), span);
                    }
                    if let Some(next_base) = env.ptr_base.get(&loc).cloned()
                        && next_base != Place::Local(loc)
                    {
                        cur = next_base;
                        continue;
                    }
                    break;
                }
                Place::Global(gid) => {
                    let gname = self.module.globals[gid.index()].name.clone();
                    let joined = env
                        .local_globals
                        .get(&gname)
                        .map_or_else(|| eff.clone(), |prev| prev.join(&eff));
                    env.local_globals.insert(gname.clone(), joined.clone());
                    self.record_global_write(gname, joined, span);
                    break;
                }
                Place::Deref(inner) => {
                    if let Some(p_idx) = self.place_as_param(inner, env) {
                        env.written_deref_params.insert(p_idx);
                        env.param_deref.insert(p_idx, eff.clone());
                        self.record_out_param_write(p_idx, eff.clone(), span);
                        break;
                    }
                    cur = (**inner).clone();
                }
                Place::Index { base, .. } | Place::UnionAlias(base) => {
                    cur = (**base).clone();
                }
                Place::Field { base, field } => {
                    if self.is_this_place(base) {
                        env.obj_fields.insert((0, field.clone(), None), eff.clone());
                        self.record_this_field_write(field.clone(), None, eff.clone(), span);
                    } else if let Some(oid) = self.place_obj_id(base, env) {
                        env.obj_fields
                            .insert((oid, field.clone(), None), eff.clone());
                    }
                    break;
                }
            }
        }
    }

    pub(super) fn apply_out_arg_num_write(
        &mut self,
        arg_op: &Operand,
        nr: NumRangeEffect,
        env: &mut AbsEnv,
    ) {
        let Operand::Copy(place) = arg_op else {
            return;
        };
        let mut cur = place.clone();
        for _ in 0..8 {
            match &cur {
                Place::Local(loc) => {
                    let loc = *loc;
                    if let Some(target) = env.addr_of.get(&loc).cloned() {
                        cur = target;
                        continue;
                    }
                    env.local_num_ranges.insert(loc, nr.clone());
                    if let Some(&p_idx) = self.local_to_param.get(&loc) {
                        env.param_deref_num_ranges.insert(p_idx, nr.clone());
                        self.record_out_param_num_range(p_idx, nr.clone());
                    }
                    if let Some(next_base) = env.ptr_base.get(&loc).cloned()
                        && next_base != Place::Local(loc)
                    {
                        cur = next_base;
                        continue;
                    }
                    break;
                }
                Place::Global(gid) => {
                    let gname = self.module.globals[gid.index()].name.clone();
                    env.local_global_num_ranges
                        .insert(gname.clone(), nr.clone());
                    self.record_global_num_write(gname, nr.clone());
                    break;
                }
                Place::Deref(inner) => {
                    if let Some(p_idx) = self.place_as_param(inner, env) {
                        env.param_deref_num_ranges.insert(p_idx, nr.clone());
                        self.record_out_param_num_range(p_idx, nr.clone());
                        break;
                    }
                    cur = (**inner).clone();
                }
                Place::Field { base, field } => {
                    if self.is_this_place(base) {
                        env.obj_field_num_ranges
                            .insert((0, field.clone(), None), nr.clone());
                        self.record_this_field_num_write(field.clone(), nr.clone());
                    } else if let Some(oid) = self.place_obj_id(base, env) {
                        env.obj_field_num_ranges
                            .insert((oid, field.clone(), None), nr.clone());
                    }
                    break;
                }
                Place::Index { base, .. } | Place::UnionAlias(base) => {
                    cur = (**base).clone();
                }
            }
        }
    }

    fn apply_out_buffer_source(
        &mut self,
        method_leaf: &str,
        args: &[Operand],
        arg_effects: &[ValueEffect],
        tainted: &ValueEffect,
        env: &mut AbsEnv,
        span: (u32, u32),
    ) {
        if !matches!(self.module.language, "c" | "cpp") {
            return;
        }
        let low = method_leaf.to_ascii_lowercase();
        match low.as_str() {
            "fgets" | "fgetws" | "gets" | "fread" | "getline" => {
                if let Some(buf) = args.first() {
                    self.apply_buffer_write(buf, tainted.clone(), env, span);
                }
            }
            "recv" | "recvfrom" | "recvmsg" | "read" => {
                if let Some(buf) = args.get(1) {
                    self.apply_buffer_write(buf, tainted.clone(), env, span);
                }
            }
            "scanf" | "fscanf" => {
                let fmt_idx = if low == "scanf" { 0 } else { 1 };
                let num_ty = match arg_effects.get(fmt_idx) {
                    Some(ValueEffect::ConstStr(fmt)) => parse_scanf_numeric_type(fmt),
                    _ => None,
                };
                for dst in args.iter().skip(fmt_idx + 1) {
                    if let Some(ref ty) = num_ty {
                        self.apply_out_arg_num_write(
                            dst,
                            NumRangeEffect::full_type(ty.clone(), true),
                            env,
                        );
                    } else {
                        self.apply_buffer_write(dst, tainted.clone(), env, span);
                    }
                }
            }
            _ => {}
        }
    }

    fn apply_buffer_copy_call(
        &mut self,
        method_leaf: &str,
        site: &CallSite<'_>,
        env: &mut AbsEnv,
    ) -> bool {
        if !matches!(self.module.language, "c" | "cpp") {
            return false;
        }
        let low = method_leaf.to_ascii_lowercase();
        match low.as_str() {
            "strcpy" | "strncpy" | "strcat" | "strncat" | "memcpy" | "memmove" | "wcscpy"
            | "wcsncpy" | "wcscat" | "wcsncat" => {
                if let (Some(dst), Some(src_eff)) = (site.args.first(), site.arg_effects.get(1)) {
                    self.apply_buffer_write(dst, src_eff.clone(), env, site.span);
                    return true;
                }
                false
            }
            "sprintf" | "snprintf" | "swprintf" | "snwprintf" => {
                let Some(dst) = site.args.first() else {
                    return false;
                };
                let start = if matches!(low.as_str(), "snprintf" | "snwprintf") {
                    2
                } else {
                    1
                };
                let mut combined = ValueEffect::Unknown;
                for eff in site.arg_effects.iter().skip(start) {
                    combined = combined.join(eff);
                }
                self.apply_buffer_write(dst, combined, env, site.span);
                true
            }
            "sscanf" => {
                let Some(src_eff) = site.arg_effects.first() else {
                    return false;
                };
                let num_ty = match site.arg_effects.get(1) {
                    Some(ValueEffect::ConstStr(fmt)) => parse_scanf_numeric_type(fmt),
                    _ => None,
                };
                let is_external = src_eff.is_tainted() || effect_param_idx(src_eff).is_some();
                for dst in site.args.iter().skip(2) {
                    if let Some(ref ty) = num_ty {
                        self.apply_out_arg_num_write(
                            dst,
                            NumRangeEffect::full_type(ty.clone(), is_external),
                            env,
                        );
                    } else {
                        self.apply_buffer_write(dst, src_eff.clone(), env, site.span);
                    }
                }
                true
            }
            _ => false,
        }
    }

    fn eval_allocator_call(
        &mut self,
        method_leaf: &str,
        args: &[Operand],
        arg_effects: &[ValueEffect],
        env: &AbsEnv,
        span: (u32, u32),
    ) -> Option<ValueEffect> {
        if !matches!(self.module.language, "c" | "cpp") {
            return None;
        }
        let low = method_leaf.to_ascii_lowercase();
        match low.as_str() {
            "malloc" | "xmalloc" | "alloca" => {
                if let Some(sz) = arg_effects.first() {
                    self.check_alloc_size_fault(sz, env, span);
                }
                let kind = if low == "alloca" {
                    AllocKind::Stack
                } else {
                    AllocKind::Malloc
                };
                let (cap_elems, cap_param) =
                    extract_alloc_capacity(args.first(), arg_effects.first(), env);
                Some(ValueEffect::Alloc {
                    kind,
                    elem_bytes: 1,
                    cap_elems,
                    cap_param,
                    class_name: None,
                })
            }
            "calloc" => {
                if let Some(sz) = arg_effects.first() {
                    self.check_alloc_size_fault(sz, env, span);
                }
                let (cap_elems, cap_param) =
                    extract_alloc_capacity(args.first(), arg_effects.first(), env);
                let elem_bytes = match arg_effects.get(1) {
                    Some(ValueEffect::ConstInt(n, _)) if *n > 0 => u32::try_from(*n).unwrap_or(1),
                    _ => 1,
                };
                Some(ValueEffect::Alloc {
                    kind: AllocKind::Malloc,
                    elem_bytes,
                    cap_elems,
                    cap_param,
                    class_name: None,
                })
            }
            "realloc" => {
                if let Some(sz) = arg_effects.get(1) {
                    self.check_alloc_size_fault(sz, env, span);
                }
                let (cap_elems, cap_param) =
                    extract_alloc_capacity(args.get(1), arg_effects.get(1), env);
                Some(ValueEffect::Alloc {
                    kind: AllocKind::Malloc,
                    elem_bytes: 1,
                    cap_elems,
                    cap_param,
                    class_name: None,
                })
            }
            "strdup" | "strndup" | "wcsdup" => Some(ValueEffect::Alloc {
                kind: AllocKind::Malloc,
                elem_bytes: 1,
                cap_elems: None,
                cap_param: None,
                class_name: None,
            }),
            _ => None,
        }
    }

    fn eval_sanitizer_or_transform(
        &self,
        info: &CallInfo,
        site: &CallSite<'_>,
        env: &AbsEnv,
    ) -> Option<(ValueEffect, Vec<StringTransform>)> {
        let lang = self.module.language;
        let leaf_low = info.method_leaf.to_ascii_lowercase();

        if let Some(enc) =
            charset::lookup_stdlib_encoder(lang, &info.full_callee, &info.method_leaf)
        {
            let target_eff = match site.callee {
                Callee::Method { receiver, .. } if site.args.is_empty() => {
                    self.eval_operand_readonly(receiver, env)
                }
                _ => {
                    if site.arg_effects.len() >= 2
                        && matches!(enc.kind, charset::EncoderKind::SqlQuoteEscape)
                        && !site.arg_effects[0].is_tainted()
                        && !matches!(
                            site.arg_effects[0],
                            ValueEffect::Param(_) | ValueEffect::ParamTransformed { .. }
                        )
                    {
                        site.arg_effects[1].clone()
                    } else {
                        site.arg_effects
                            .first()
                            .cloned()
                            .unwrap_or(ValueEffect::Unknown)
                    }
                }
            };
            let cs_opt = match enc.kind {
                charset::EncoderKind::Charset(cs) => Some(cs),
                charset::EncoderKind::SqlQuoteEscape => Some(MapleCharSet128::after_sql_escape()),
                charset::EncoderKind::PhpHtmlEscape => {
                    let arg_strs: Vec<String> = site
                        .args
                        .iter()
                        .map(|a| self.operand_expr_path(a).unwrap_or_default())
                        .collect();
                    Some(charset::charset_for_php_html_escape(&arg_strs))
                }
                charset::EncoderKind::ShellQuote | charset::EncoderKind::LdapEscape => None,
            };
            let mut clear = enc.clear_mask;
            if let Some(cs) = cs_opt
                && !matches!(enc.kind, charset::EncoderKind::SqlQuoteEscape)
            {
                clear |= charset::hazards_cleared_by_charset(cs);
            }
            let transformed = apply_transform_to_effect(&target_eff, clear, cs_opt, "", "", None);
            let xforms = cs_opt
                .map(|cs| vec![StringTransform::StripCharset(cs)])
                .unwrap_or_default();
            return Some((transformed, xforms));
        }

        self.eval_string_replace_or_regex_strip(lang, &leaf_low, site, env)
    }

    fn callee_recv_is_request_param(&self, callee: &Callee) -> bool {
        let Callee::Method { receiver, .. } = callee else {
            return false;
        };
        let Operand::Copy(p) = receiver else {
            return false;
        };
        let mut place: &Place = p;
        for _ in 0..6 {
            match place {
                Place::Field { base, .. }
                | Place::Index { base, .. }
                | Place::Deref(base)
                | Place::UnionAlias(base) => place = base.as_ref(),
                Place::Local(loc) => {
                    let Some(local) = self.func.locals.get(loc.index()) else {
                        return false;
                    };
                    if !local.is_param {
                        return false;
                    }
                    if catalog::is_request_param(
                        self.module.language,
                        local.type_name.as_deref(),
                        &[],
                    ) {
                        return true;
                    }
                    let nlow = local.name.trim_start_matches('$').to_ascii_lowercase();
                    return matches!(nlow.as_str(), "req" | "request");
                }
                Place::Global(_) => return false,
            }
        }
        false
    }

    fn eval_string_replace_or_regex_strip(
        &self,
        lang: &str,
        leaf_low: &str,
        site: &CallSite<'_>,
        env: &AbsEnv,
    ) -> Option<(ValueEffect, Vec<StringTransform>)> {
        if let Callee::Method { receiver, .. } = site.callee
            && matches!(leaf_low, "replace" | "replaceall" | "gsub")
            && site.args.len() >= 2
        {
            let subj_eff = self.eval_operand_readonly(receiver, env);
            let mut xforms = self.operand_transforms(receiver, env);
            return build_replace_transform(
                lang,
                leaf_low,
                &subj_eff,
                site.args.first()?,
                site.arg_effects.first()?,
                site.arg_effects.get(1)?,
                &mut xforms,
            );
        }

        if matches!(
            leaf_low,
            "str_replace" | "str_ireplace" | "preg_replace" | "sub"
        ) && site.args.len() >= 3
        {
            let subj_op = site.args.get(2)?;
            let subj_eff = site.arg_effects.get(2)?;
            let mut xforms = self.operand_transforms(subj_op, env);
            return build_replace_transform(
                lang,
                leaf_low,
                subj_eff,
                site.args.first()?,
                site.arg_effects.first()?,
                site.arg_effects.get(1)?,
                &mut xforms,
            );
        }

        None
    }
}
