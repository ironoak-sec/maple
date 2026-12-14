//! Statement & CFG lowering (`HirStmt` -> `BasicBlock`s).
//!
//! Lowers all 13 [`ironoak_hir::HirStmt`] variants into explicit CFG blocks:
//! variable/array/reference declarations, assignments, short-circuit `If` branches,
//! `Switch`/`Match` dispatch with C fallthrough, `while`/`do-while`/`for`/`for-each` loops,
//! `try`/`catch`/`finally`, `break`/`continue`, `return`, `throw`, and lifted local functions.

use ironoak_hir::{
    AssignOp, BinOp, HirExpr, HirFn, HirLiteral, HirStmt, HirTarget, HirTemplatePart, Span, UnaryOp,
};

use crate::ir::{
    AllocKind, BlockId, Callee, LocalId, MirInstKind, MirTerm, MirType, Operand, Place, Rvalue,
};

use super::preproc::{
    count_leading_derefs, detect_stack_array, is_ident_continue, is_simple_ident, is_union_type,
};
use super::{FnBuilder, clean_var_name, is_ref_local, parse_mir_type, slice_span, span_tuple};

pub(super) struct LocalDecl {
    pub(super) name: String,
    pub(super) ty: MirType,
    pub(super) type_name: Option<String>,
    pub(super) is_param: bool,
    pub(super) is_ref_param: bool,
    pub(super) is_const: bool,
    pub(super) is_union: bool,
    pub(super) stack_array_len: Option<u32>,
    pub(super) span: (u32, u32),
}

struct LoopParts<'s> {
    init: Option<&'s HirStmt>,
    cond: Option<&'s HirExpr>,
    update: Option<&'s HirStmt>,
    iter_var: Option<&'s HirTarget>,
    iter_expr: Option<&'s HirExpr>,
    body: &'s [HirStmt],
    is_do_while: bool,
    span: Span,
}

#[derive(Clone, Debug)]
pub(super) struct LoopTarget {
    pub(super) label: Option<String>,
    pub(super) break_bb: BlockId,
    pub(super) continue_bb: Option<BlockId>,
}

impl<'m, 'a> FnBuilder<'m, 'a> {
    // -------------------------------------------------------------------------
    // Statement Lowering (all 13 `HirStmt` variants)
    // -------------------------------------------------------------------------

    pub(super) fn lower_stmts(&mut self, stmts: &[HirStmt]) {
        for stmt in stmts {
            if self.terminated {
                break;
            }
            self.emit_pending_c_fn_ptr_decls_before(stmt.span());
            self.lower_stmt(stmt);
        }
    }

    pub(super) fn lower_stmt(&mut self, stmt: &HirStmt) {
        match stmt {
            HirStmt::VarDecl {
                target,
                ty,
                init,
                is_const,
                span,
            } => self.lower_var_decl(target, ty.as_deref(), init.as_ref(), *is_const, *span),

            HirStmt::Assign {
                target,
                op,
                value,
                span,
            } => {
                if matches!(target, HirTarget::Wildcard)
                    && *op == AssignOp::Assign
                    && self.try_lower_inline_fn_ptr_stmt(*span, Some(value), None)
                {
                    return;
                }
                self.lower_assign_stmt(target, *op, value, *span);
            }

            HirStmt::Expr { expr, span } => {
                if self.mctx.lang == "csharp"
                    && self.try_lower_csharp_raw_resource_decl(expr, *span)
                {
                    return;
                }
                let raw_fallback = match expr {
                    HirExpr::Raw { text, .. } => Some(text.as_str()),
                    _ => None,
                };
                if self.try_lower_inline_fn_ptr_stmt(*span, None, raw_fallback) {
                    return;
                }
                let _ = self.lower_expr(expr);
            }

            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => self.lower_if(cond, then_body, else_body),

            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                span,
            } => self.lower_switch(scrutinee, arms, default, *span),

            HirStmt::Loop {
                init,
                cond,
                update,
                iter_var,
                iter_expr,
                body,
                is_do_while,
                span,
            } => self.lower_loop(LoopParts {
                init: init.as_deref(),
                cond: cond.as_ref(),
                update: update.as_deref(),
                iter_var: iter_var.as_ref(),
                iter_expr: iter_expr.as_ref(),
                body,
                is_do_while: *is_do_while,
                span: *span,
            }),

            HirStmt::Try {
                body,
                catches,
                finally,
                span,
            } => self.lower_try(body, catches, finally, *span),

            HirStmt::Return { value, span } => {
                let op = value.as_ref().map(|e| self.lower_expr(e));
                self.terminate(MirTerm::Return(op, span_tuple(*span)));
            }

            HirStmt::Throw { value, .. } => {
                if let Some(v) = value {
                    let _ = self.lower_expr(v);
                }
                if let Some(&catch_bb) = self.catch_stack.last() {
                    self.terminate(MirTerm::Goto(catch_bb));
                } else {
                    self.terminate(MirTerm::Unreachable);
                }
            }

            HirStmt::Break { label, .. } => {
                if let Some(target) = self.find_break_target(label.as_deref()) {
                    self.terminate(MirTerm::Goto(target));
                } else {
                    self.terminate(MirTerm::Unreachable);
                }
            }

            HirStmt::Continue { label, .. } => {
                if let Some(target) = self.find_continue_target(label.as_deref()) {
                    self.terminate(MirTerm::Goto(target));
                } else {
                    self.terminate(MirTerm::Unreachable);
                }
            }

            HirStmt::Block { stmts, span } => {
                self.push_scope();
                self.lower_stmts(stmts);
                self.flush_pending_c_fn_ptr_decls_in_block(span_tuple(*span));
                self.pop_scope();
            }

            HirStmt::LocalFn(hf) => self.lower_local_fn(hf),
        }
    }

    fn lower_var_decl(
        &mut self,
        target: &HirTarget,
        raw_ty: Option<&str>,
        init: Option<&HirExpr>,
        is_const: bool,
        span: Span,
    ) {
        let sp = span_tuple(span);
        let decl_slice = slice_span(self.mctx.source, span);

        // In `<module>`, top-level VarDecls were already registered as MirGlobals;
        // emit their runtime initialization store into `Place::Global`.
        if self.is_module_fn
            && let HirTarget::Ident(name) = target
            && let Some(&gid) = self.mctx.global_by_name.get(name)
        {
            if let Some(init_expr) = init {
                let val = self.lower_expr(init_expr);
                self.emit(
                    MirInstKind::Store {
                        place: Place::Global(gid),
                        value: val,
                    },
                    sp,
                );
            }
            return;
        }

        match target {
            HirTarget::Ident(raw_name) => {
                let name = clean_var_name(raw_name);
                let ty_str = raw_ty.unwrap_or("");
                let is_ref = is_ref_local(self.mctx.lang, ty_str, decl_slice);
                let is_fn_ptr = ty_str.contains("(*") || decl_slice.contains("(*");
                let is_union = is_union_type(&self.mctx.unions, ty_str);

                // Detect C/C++ stack array declarations (`char buf[100]`, `char buf[FILENAME_MAX]`,
                // `int a[] = {1, 2}`, or VLA `char buf[n]`).
                let stack_array = if matches!(self.mctx.lang, "c" | "cpp") {
                    detect_stack_array(ty_str, decl_slice, &name, init, &self.mctx.defines)
                } else {
                    None
                };

                let mut is_c_ptr_decl = false;
                let (mir_ty, stack_len) = if let Some(ref spec) = stack_array {
                    let elem_ty = parse_mir_type(self.mctx.lang, &spec.elem_ty_str);
                    let elem_bits = elem_ty
                        .byte_width()
                        .filter(|&b| b > 0)
                        .and_then(|b| u8::try_from(b * 8).ok());
                    (MirType::Ptr { elem_bits }, spec.const_len)
                } else {
                    let mut t = parse_mir_type(self.mctx.lang, ty_str);
                    if matches!(self.mctx.lang, "c" | "cpp")
                        && !is_fn_ptr
                        && !ty_str.contains('*')
                        && !ty_str.contains('[')
                        && (raw_name.contains('*') || is_c_ptr_declarator(decl_slice, &name))
                    {
                        let elem_bits = t
                            .byte_width()
                            .filter(|&b| b > 0)
                            .and_then(|b| u8::try_from(b * 8).ok());
                        t = MirType::Ptr { elem_bits };
                        is_c_ptr_decl = true;
                    }
                    if t == MirType::Unknown
                        && let Some(ie) = init
                    {
                        t = self.infer_expr_type(ie);
                    }
                    (t, None)
                };

                let type_name = if is_c_ptr_decl && !ty_str.trim().is_empty() {
                    Some(format!("{} *", ty_str.trim()))
                } else {
                    (!ty_str.trim().is_empty()).then(|| ty_str.trim().to_string())
                };
                let local_id = self.alloc_local(LocalDecl {
                    name: name.clone(),
                    ty: mir_ty.clone(),
                    type_name,
                    is_param: false,
                    is_ref_param: is_ref,
                    is_const,
                    is_union,
                    stack_array_len: stack_len,
                    span: sp,
                });
                if is_c_ptr_decl && !ty_str.trim().is_empty() {
                    self.local_raw_tys
                        .insert(local_id, format!("{} *", ty_str.trim()));
                } else if !ty_str.is_empty() {
                    self.local_raw_tys.insert(local_id, ty_str.to_string());
                } else if let Some(ref spec) = stack_array {
                    self.local_raw_tys
                        .insert(local_id, format!("{}[]", spec.elem_ty_str));
                }
                if is_fn_ptr {
                    self.callable_locals.insert(local_id);
                }

                // Initialize reference local `T &r = x` BEFORE binding `r` so `x` resolves cleanly.
                if is_ref {
                    if let Some(init_expr) = init {
                        let place = self.lower_expr_as_place(init_expr);
                        self.emit(
                            MirInstKind::Assign {
                                dest: local_id,
                                rvalue: Rvalue::AddrOf(place),
                            },
                            sp,
                        );
                    }
                    self.bind_name(&name, local_id);
                    return;
                }

                // Stack array allocation + element/string initializer.
                if let Some(ref spec) = stack_array {
                    let elem_ty = parse_mir_type(self.mctx.lang, &spec.elem_ty_str);
                    let elem_bytes = elem_ty.byte_width().unwrap_or(1).max(1);
                    let count = self.lower_stack_array_count(spec.const_len, &spec.size_expr, sp);
                    self.emit(
                        MirInstKind::Assign {
                            dest: local_id,
                            rvalue: Rvalue::Alloc {
                                kind: AllocKind::Stack,
                                count,
                                elem_bytes,
                                class_name: None,
                            },
                        },
                        sp,
                    );
                    self.bind_name(&name, local_id);
                    if let Some(init_expr) = init {
                        self.emit_stack_array_init(local_id, init_expr, sp);
                    }
                    return;
                }

                // Standard local declaration.
                if let Some(init_expr) = init {
                    if matches!(init_expr, HirExpr::Closure { .. }) {
                        self.callable_locals.insert(local_id);
                    }
                    let val = if is_fn_ptr {
                        self.lower_fn_ptr_rhs(Some(init_expr), None, sp)
                            .unwrap_or_else(|| self.lower_expr(init_expr))
                    } else {
                        self.lower_expr(init_expr)
                    };
                    if matches!(val, Operand::FnRef(_)) {
                        self.callable_locals.insert(local_id);
                    }
                    self.emit(
                        MirInstKind::Assign {
                            dest: local_id,
                            rvalue: Rvalue::Use(val),
                        },
                        sp,
                    );
                }
                self.bind_name(&name, local_id);
            }

            HirTarget::Destructure(items) => {
                let rhs = init.map(|e| self.lower_expr(e));
                for (idx, sub) in items.iter().enumerate() {
                    let sub_val = match &rhs {
                        Some(Operand::Copy(place)) => {
                            let elem_place = Place::Index {
                                base: Box::new(place.clone()),
                                index: Box::new(Operand::ConstInt(
                                    idx as i128,
                                    MirType::Int {
                                        bits: 64,
                                        signed: false,
                                    },
                                )),
                            };
                            Some(Operand::Copy(elem_place))
                        }
                        Some(other) => Some(other.clone()),
                        None => None,
                    };
                    self.bind_destructure_target(sub, sub_val, is_const, sp);
                }
            }

            HirTarget::Wildcard => {
                if let Some(init_expr) = init {
                    let _ = self.lower_expr(init_expr);
                }
            }

            HirTarget::Field { .. } | HirTarget::Index { .. } => {
                if let Some(init_expr) = init {
                    let place = self.lower_target_place(target, sp);
                    let val = self.lower_expr(init_expr);
                    self.emit(MirInstKind::Store { place, value: val }, sp);
                }
            }
        }
    }

    /// Lowers the element count operand for a C/C++ stack array `T buf[size_expr]`.
    fn lower_stack_array_count(
        &mut self,
        const_len: Option<u32>,
        size_expr: &str,
        sp: (u32, u32),
    ) -> Operand {
        let usize_ty = MirType::Int {
            bits: 64,
            signed: false,
        };
        if let Some(len) = const_len {
            return Operand::ConstInt(len as i128, usize_ty);
        }
        if let Some(op) = self.lower_c_expr_text(size_expr, sp, 0)
            && !matches!(op, Operand::FnRef(_))
        {
            return op;
        }
        let trimmed = size_expr.trim();
        if is_simple_ident(trimmed) {
            let gid = self.mctx.register_global(
                trimmed.to_string(),
                Some("size_t"),
                None,
                true,
                false,
                sp,
            );
            return Operand::Copy(Place::Global(gid));
        }
        let tmp = self.alloc_temp(usize_ty, sp);
        Operand::Copy(Place::Local(tmp))
    }

    fn emit_stack_array_init(&mut self, arr_id: LocalId, init_expr: &HirExpr, sp: (u32, u32)) {
        match init_expr {
            HirExpr::List { elements, .. } => {
                for (idx, elem) in elements.iter().enumerate() {
                    let val = self.lower_expr(elem);
                    self.emit(
                        MirInstKind::Store {
                            place: Place::Index {
                                base: Box::new(Place::Local(arr_id)),
                                index: Box::new(Operand::ConstInt(
                                    idx as i128,
                                    MirType::Int {
                                        bits: 64,
                                        signed: false,
                                    },
                                )),
                            },
                            value: val,
                        },
                        sp,
                    );
                }
            }
            HirExpr::Lit {
                value: HirLiteral::Str(s),
                ..
            } => {
                self.emit(
                    MirInstKind::Store {
                        place: Place::Deref(Box::new(Place::Local(arr_id))),
                        value: Operand::ConstStr(s.clone()),
                    },
                    sp,
                );
            }
            other => {
                let val = self.lower_expr(other);
                // Expanded `#define BASEPATH "/tmp/"` or any string-literal initializer syncs
                // directly onto the stack region via `Deref(Local(arr_id))`.
                if matches!(val, Operand::ConstStr(_)) {
                    self.emit(
                        MirInstKind::Store {
                            place: Place::Deref(Box::new(Place::Local(arr_id))),
                            value: val,
                        },
                        sp,
                    );
                } else {
                    self.emit(
                        MirInstKind::Store {
                            place: Place::Index {
                                base: Box::new(Place::Local(arr_id)),
                                index: Box::new(Operand::ConstInt(
                                    0,
                                    MirType::Int {
                                        bits: 64,
                                        signed: false,
                                    },
                                )),
                            },
                            value: val,
                        },
                        sp,
                    );
                }
            }
        }
    }

    fn bind_destructure_target(
        &mut self,
        target: &HirTarget,
        val: Option<Operand>,
        is_const: bool,
        sp: (u32, u32),
    ) {
        match target {
            HirTarget::Ident(raw_name) => {
                let name = clean_var_name(raw_name);
                let ty = val
                    .as_ref()
                    .map(|v| self.operand_type(v))
                    .unwrap_or(MirType::Unknown);
                let id = self.alloc_local(LocalDecl {
                    name: name.clone(),
                    ty,
                    type_name: None,
                    is_param: false,
                    is_ref_param: false,
                    is_const,
                    is_union: false,
                    stack_array_len: None,
                    span: sp,
                });
                if let Some(v) = val {
                    self.emit(
                        MirInstKind::Assign {
                            dest: id,
                            rvalue: Rvalue::Use(v),
                        },
                        sp,
                    );
                }
                self.bind_name(&name, id);
            }
            HirTarget::Destructure(nested) => {
                for sub in nested {
                    self.bind_destructure_target(sub, val.clone(), is_const, sp);
                }
            }
            HirTarget::Wildcard => {}
            HirTarget::Field { .. } | HirTarget::Index { .. } => {
                if let Some(v) = val {
                    let place = self.lower_target_place(target, sp);
                    self.emit(MirInstKind::Store { place, value: v }, sp);
                }
            }
        }
    }

    fn lower_assign_stmt(&mut self, target: &HirTarget, op: AssignOp, value: &HirExpr, span: Span) {
        let sp = span_tuple(span);
        let _ = self.lower_assign_common(target, op, value, sp);
    }

    pub(super) fn lower_assign_common(
        &mut self,
        target: &HirTarget,
        op: AssignOp,
        value: &HirExpr,
        sp: (u32, u32),
    ) -> Operand {
        if matches!(target, HirTarget::Wildcard) {
            return self.lower_expr(value);
        }
        if let HirTarget::Destructure(items) = target {
            let rhs = self.lower_expr(value);
            for (idx, sub) in items.iter().enumerate() {
                let elem = match &rhs {
                    Operand::Copy(p) => Operand::Copy(Place::Index {
                        base: Box::new(p.clone()),
                        index: Box::new(Operand::ConstInt(
                            idx as i128,
                            MirType::Int {
                                bits: 64,
                                signed: false,
                            },
                        )),
                    }),
                    other => other.clone(),
                };
                if !matches!(sub, HirTarget::Wildcard) {
                    let p = self.lower_target_place(sub, sp);
                    self.emit(
                        MirInstKind::Store {
                            place: p,
                            value: elem,
                        },
                        sp,
                    );
                }
            }
            return rhs;
        }

        // Recover leading pointer dereferences (`*p = v`, `**pp = v`) stripped by HIR `expr_to_target`.
        let leading_derefs = if matches!(self.mctx.lang, "c" | "cpp" | "rust") {
            count_leading_derefs(slice_span(self.mctx.source, Span::new(sp.0, sp.1)))
        } else {
            0
        };

        let mut place = self.lower_target_place(target, sp);
        for _ in 0..leading_derefs {
            place = Place::Deref(Box::new(place));
        }

        let rhs = if op == AssignOp::Assign
            && let Place::Local(id) = &place
            && self.callable_locals.contains(id)
        {
            self.lower_fn_ptr_rhs(Some(value), None, sp)
                .unwrap_or_else(|| self.lower_expr(value))
        } else {
            self.lower_expr(value)
        };

        // Track locals assigned a closure or function pointer.
        if let Place::Local(id) = &place
            && (matches!(rhs, Operand::FnRef(_)) || matches!(value, HirExpr::Closure { .. }))
        {
            self.callable_locals.insert(*id);
        }

        let final_val = if let Some(bin_op) = assign_op_to_binop(op) {
            // Preserve the exact target `MirType` (e.g. Java `i8` byte, C# `u8` byte, `i16` short)
            // on compound ops and `++`/`--` so overflow/underflow checks retain exact bit-width.
            let target_ty = self.place_type(&place);
            let ty = if target_ty != MirType::Unknown {
                target_ty
            } else {
                self.operand_type(&rhs)
            };
            let tmp = self.alloc_temp(ty.clone(), sp);
            self.emit(
                MirInstKind::Assign {
                    dest: tmp,
                    rvalue: Rvalue::BinaryOp {
                        op: bin_op,
                        left: Operand::Copy(place.clone()),
                        right: rhs,
                        ty,
                    },
                },
                sp,
            );
            Operand::Copy(Place::Local(tmp))
        } else {
            rhs
        };

        self.emit(
            MirInstKind::Store {
                place,
                value: final_val.clone(),
            },
            sp,
        );
        final_val
    }

    fn lower_if(&mut self, cond: &HirExpr, then_body: &[HirStmt], else_body: &[HirStmt]) {
        if else_body.is_empty() {
            let then_bb = self.new_block();
            let join_bb = self.new_block();
            self.lower_cond_branch(cond, then_bb, join_bb);

            self.switch_to(then_bb);
            self.push_scope();
            self.lower_stmts(then_body);
            self.pop_scope();
            if !self.terminated {
                self.terminate(MirTerm::Goto(join_bb));
            }

            self.switch_to(join_bb);
            return;
        }

        let then_bb = self.new_block();
        let else_bb = self.new_block();
        self.lower_cond_branch(cond, then_bb, else_bb);

        self.switch_to(then_bb);
        self.push_scope();
        self.lower_stmts(then_body);
        self.pop_scope();
        let then_end = (!self.terminated).then_some(self.cur_bb);

        self.switch_to(else_bb);
        self.push_scope();
        self.lower_stmts(else_body);
        self.pop_scope();
        let else_end = (!self.terminated).then_some(self.cur_bb);

        if then_end.is_some() || else_end.is_some() {
            let join_bb = self.new_block();
            if let Some(bb) = then_end {
                self.blocks[bb.index()].term = MirTerm::Goto(join_bb);
            }
            if let Some(bb) = else_end {
                self.blocks[bb.index()].term = MirTerm::Goto(join_bb);
            }
            self.switch_to(join_bb);
        } else {
            self.terminated = true;
        }
    }

    /// Lowers a branch condition with full short-circuit splitting for `&&`, `||`, and `!(a &&/|| b)`.
    pub(super) fn lower_cond_branch(&mut self, cond: &HirExpr, then_bb: BlockId, else_bb: BlockId) {
        match cond {
            HirExpr::Binary {
                op: BinOp::And,
                left,
                right,
                ..
            } => {
                let rhs_bb = self.new_block();
                self.lower_cond_branch(left, rhs_bb, else_bb);
                self.switch_to(rhs_bb);
                self.lower_cond_branch(right, then_bb, else_bb);
            }
            HirExpr::Binary {
                op: BinOp::Or,
                left,
                right,
                ..
            } => {
                let rhs_bb = self.new_block();
                self.lower_cond_branch(left, then_bb, rhs_bb);
                self.switch_to(rhs_bb);
                self.lower_cond_branch(right, then_bb, else_bb);
            }
            HirExpr::Unary {
                op: UnaryOp::Not,
                operand,
                ..
            } if matches!(
                operand.as_ref(),
                HirExpr::Binary {
                    op: BinOp::And | BinOp::Or,
                    ..
                }
            ) =>
            {
                self.lower_cond_branch(operand, else_bb, then_bb);
            }
            _ => {
                let cond_op = self.lower_expr(cond);
                self.terminate(MirTerm::Branch {
                    cond: cond_op,
                    then_bb,
                    else_bb,
                    span: span_tuple(cond.span()),
                });
            }
        }
    }

    fn lower_loop(&mut self, lp: LoopParts<'_>) {
        let LoopParts {
            init,
            cond,
            update,
            iter_var,
            iter_expr,
            body,
            is_do_while,
            span,
        } = lp;
        let sp = span_tuple(span);
        self.push_scope();

        if is_do_while {
            let body_bb = self.new_block();
            let cond_bb = self.new_block();
            let exit_bb = self.new_block();

            self.terminate(MirTerm::Goto(body_bb));
            self.loop_stack.push(LoopTarget {
                label: None,
                break_bb: exit_bb,
                continue_bb: Some(cond_bb),
            });

            self.switch_to(body_bb);
            self.lower_stmts(body);
            if !self.terminated {
                self.terminate(MirTerm::Goto(cond_bb));
            }

            self.switch_to(cond_bb);
            if let Some(c) = cond {
                self.lower_cond_branch(c, body_bb, exit_bb);
            } else {
                self.terminate(MirTerm::Goto(exit_bb));
            }

            self.loop_stack.pop();
            self.pop_scope();
            self.switch_to(exit_bb);
            return;
        }

        if let Some(init_stmt) = init {
            self.lower_stmt(init_stmt);
        }

        // Evaluate `iter_expr` into a `Place` (storing non-place operands into a temp `_iter`
        // local) so the loop body can bind `iter_var` from `Place::Index { base, index: 0 }`.
        let mut synthetic_go_vars: Option<Vec<String>> = None;
        let iter_place = if let Some(e) = iter_expr {
            let op = self.lower_expr(e);
            Some(self.materialize_iter_place(op, sp))
        } else if self.mctx.lang == "go"
            && iter_var.is_none()
            && cond.is_none()
            && let Some((vars, coll_expr)) =
                parse_go_range_header(slice_span(self.mctx.source, span))
        {
            synthetic_go_vars = Some(vars);
            let coll_op = self.lower_go_range_coll(&coll_expr, sp);
            Some(self.materialize_iter_place(coll_op, sp))
        } else {
            None
        };

        let header_bb = self.new_block();
        let body_bb = self.new_block();
        let latch_bb = self.new_block();
        let exit_bb = self.new_block();

        self.terminate(MirTerm::Goto(header_bb));
        self.switch_to(header_bb);

        if let Some(c) = cond {
            self.lower_cond_branch(c, body_bb, exit_bb);
        } else if let Some(ref coll_place) = iter_place {
            let has_next = self.alloc_temp(MirType::Bool, sp);
            self.emit(
                MirInstKind::Call {
                    dest: Some(has_next),
                    callee: Callee::Method {
                        receiver: Operand::Copy(coll_place.clone()),
                        method: "__has_next__".into(),
                    },
                    args: Vec::new(),
                    arg_names: Vec::new(),
                    is_new: false,
                },
                sp,
            );
            self.terminate(MirTerm::Branch {
                cond: Operand::Copy(Place::Local(has_next)),
                then_bb: body_bb,
                else_bb: exit_bb,
                span: sp,
            });
        } else {
            self.terminate(MirTerm::Goto(body_bb));
        }

        self.loop_stack.push(LoopTarget {
            label: None,
            break_bb: exit_bb,
            continue_bb: Some(latch_bb),
        });

        self.switch_to(body_bb);
        if let Some(iv) = iter_var {
            let elem_val = if let Some(ref coll_place) = iter_place {
                Operand::Copy(Place::Index {
                    base: Box::new(coll_place.clone()),
                    index: Box::new(Operand::ConstInt(
                        0,
                        MirType::Int {
                            bits: 64,
                            signed: false,
                        },
                    )),
                })
            } else {
                Operand::ConstNull
            };
            self.bind_destructure_target(iv, Some(elem_val), false, sp);
        } else if let Some(vars) = synthetic_go_vars
            && let Some(ref coll_place) = iter_place
        {
            let elem_val = Operand::Copy(Place::Index {
                base: Box::new(coll_place.clone()),
                index: Box::new(Operand::ConstInt(
                    0,
                    MirType::Int {
                        bits: 64,
                        signed: false,
                    },
                )),
            });
            for var_name in vars {
                if var_name == "_" {
                    continue;
                }
                let target = HirTarget::Ident(var_name);
                self.bind_destructure_target(&target, Some(elem_val.clone()), false, sp);
            }
        }
        self.lower_stmts(body);
        if !self.terminated {
            self.terminate(MirTerm::Goto(latch_bb));
        }

        self.switch_to(latch_bb);
        if let Some(upd) = update {
            self.lower_stmt(upd);
        }
        if !self.terminated {
            self.terminate(MirTerm::Goto(header_bb));
        }

        self.loop_stack.pop();
        self.pop_scope();
        self.switch_to(exit_bb);
    }

    fn lower_try(
        &mut self,
        body: &[HirStmt],
        catches: &[ironoak_hir::HirCatch],
        finally: &[HirStmt],
        span: Span,
    ) {
        let sp = span_tuple(span);
        if self.mctx.lang == "csharp"
            && catches.is_empty()
            && finally.is_empty()
            && self.try_lower_csharp_using_stmt(body, span)
        {
            return;
        }
        if catches.is_empty() {
            self.push_scope();
            self.lower_stmts(body);
            self.pop_scope();
            if !finally.is_empty() && !self.terminated {
                self.push_scope();
                self.lower_stmts(finally);
                self.pop_scope();
            }
            return;
        }

        let catch_bbs: Vec<BlockId> = (0..catches.len()).map(|_| self.new_block()).collect();
        let after_try_bb = self.new_block();

        self.catch_stack.push(catch_bbs[0]);
        self.push_scope();
        self.lower_stmts(body);
        self.pop_scope();
        self.catch_stack.pop();

        if !self.terminated {
            let exc_flag = self.alloc_temp(MirType::Bool, sp);
            self.emit(
                MirInstKind::Assign {
                    dest: exc_flag,
                    rvalue: Rvalue::RawExpr("__exception__".into()),
                },
                sp,
            );
            self.terminate(MirTerm::Branch {
                cond: Operand::Copy(Place::Local(exc_flag)),
                then_bb: catch_bbs[0],
                else_bb: after_try_bb,
                span: sp,
            });
        }

        for (i, catch) in catches.iter().enumerate() {
            self.switch_to(catch_bbs[i]);
            self.push_scope();
            if let Some(ref var) = catch.var_name {
                let c_ty = catch
                    .ty
                    .as_deref()
                    .map(|t| parse_mir_type(self.mctx.lang, t))
                    .unwrap_or(MirType::Aggregate);
                let id = self.alloc_local(LocalDecl {
                    name: var.clone(),
                    ty: c_ty,
                    type_name: catch.ty.clone(),
                    is_param: false,
                    is_ref_param: false,
                    is_const: false,
                    is_union: false,
                    stack_array_len: None,
                    span: span_tuple(catch.span),
                });
                self.bind_name(var, id);
            }
            // If another catch clause follows, branch between matching this handler and falling to the next.
            if i + 1 < catches.len() {
                let handler_bb = self.new_block();
                let match_tmp = self.alloc_temp(MirType::Bool, span_tuple(catch.span));
                self.emit(
                    MirInstKind::Assign {
                        dest: match_tmp,
                        rvalue: Rvalue::RawExpr("__catch_match__".into()),
                    },
                    span_tuple(catch.span),
                );
                self.terminate(MirTerm::Branch {
                    cond: Operand::Copy(Place::Local(match_tmp)),
                    then_bb: handler_bb,
                    else_bb: catch_bbs[i + 1],
                    span: span_tuple(catch.span),
                });
                self.switch_to(handler_bb);
            }
            self.lower_stmts(&catch.body);
            self.pop_scope();
            if !self.terminated {
                self.terminate(MirTerm::Goto(after_try_bb));
            }
        }

        self.switch_to(after_try_bb);
        if !finally.is_empty() {
            self.push_scope();
            self.lower_stmts(finally);
            self.pop_scope();
        }
    }

    fn lower_local_fn(&mut self, hf: &HirFn) {
        let lifted_qname = format!("{}::{}", self.qualified_name, hf.name);
        let captures = self.collect_captured_locals(&hf.params, &hf.body);
        self.mctx
            .lower_function_with_qname(hf, None, lifted_qname.clone());

        let sp = span_tuple(hf.span);
        let local_id = self.alloc_local(LocalDecl {
            name: hf.name.clone(),
            ty: MirType::Ptr { elem_bits: None },
            type_name: None,
            is_param: false,
            is_ref_param: false,
            is_const: true,
            is_union: false,
            stack_array_len: None,
            span: sp,
        });
        self.callable_locals.insert(local_id);
        self.emit(
            MirInstKind::Assign {
                dest: local_id,
                rvalue: Rvalue::Closure {
                    fn_name: lifted_qname,
                    captures,
                },
            },
            sp,
        );
        self.bind_name(&hf.name, local_id);
    }

    fn materialize_iter_place(&mut self, op: Operand, sp: (u32, u32)) -> Place {
        match op {
            Operand::Copy(place) => place,
            other => {
                let idx = self.temp_counter;
                self.temp_counter += 1;
                let ty = self.operand_type(&other);
                let iter_tmp = self.alloc_local(LocalDecl {
                    name: format!("_iter{idx}"),
                    ty,
                    type_name: None,
                    is_param: false,
                    is_ref_param: false,
                    is_const: false,
                    is_union: false,
                    stack_array_len: None,
                    span: sp,
                });
                self.emit(
                    MirInstKind::Assign {
                        dest: iter_tmp,
                        rvalue: Rvalue::Use(other),
                    },
                    sp,
                );
                Place::Local(iter_tmp)
            }
        }
    }

    fn lower_go_range_coll(&mut self, coll_expr: &str, sp: (u32, u32)) -> Operand {
        let trimmed = coll_expr.trim();
        if is_simple_ident(trimmed) {
            return self.lower_ident_expr(trimmed, sp);
        }
        if let Some((base_s, field_s)) = trimmed.rsplit_once('.')
            && is_simple_ident(base_s.trim())
            && is_simple_ident(field_s.trim())
        {
            let base_op = self.lower_ident_expr(base_s.trim(), sp);
            let base_place = self.materialize_iter_place(base_op, sp);
            return Operand::Copy(Place::Field {
                base: Box::new(base_place),
                field: field_s.trim().to_string(),
            });
        }
        let tmp = self.alloc_temp(MirType::Aggregate, sp);
        self.emit(
            MirInstKind::Assign {
                dest: tmp,
                rvalue: Rvalue::RawExpr(trimmed.to_string()),
            },
            sp,
        );
        Operand::Copy(Place::Local(tmp))
    }

    fn find_break_target(&self, label: Option<&str>) -> Option<BlockId> {
        if let Some(lbl) = label {
            self.loop_stack
                .iter()
                .rev()
                .find(|t| t.label.as_deref() == Some(lbl))
                .or_else(|| self.loop_stack.last())
                .map(|t| t.break_bb)
        } else {
            self.loop_stack.last().map(|t| t.break_bb)
        }
    }

    fn find_continue_target(&self, label: Option<&str>) -> Option<BlockId> {
        if let Some(lbl) = label {
            self.loop_stack
                .iter()
                .rev()
                .find(|t| t.label.as_deref() == Some(lbl) && t.continue_bb.is_some())
                .and_then(|t| t.continue_bb)
                .or_else(|| self.loop_stack.iter().rev().find_map(|t| t.continue_bb))
        } else {
            self.loop_stack.iter().rev().find_map(|t| t.continue_bb)
        }
    }
}

fn assign_op_to_binop(op: AssignOp) -> Option<BinOp> {
    match op {
        AssignOp::Assign => None,
        AssignOp::AddAssign => Some(BinOp::Add),
        AssignOp::SubAssign => Some(BinOp::Sub),
        AssignOp::MulAssign => Some(BinOp::Mul),
        AssignOp::DivAssign => Some(BinOp::Div),
        AssignOp::ModAssign => Some(BinOp::Mod),
        AssignOp::ConcatAssign => Some(BinOp::Concat),
        AssignOp::BitOrAssign => Some(BinOp::BitOr),
        AssignOp::BitAndAssign => Some(BinOp::BitAnd),
        AssignOp::NullCoalesceAssign => Some(BinOp::NullCoalesce),
    }
}

/// Recovers Go `for k, v := range xs { ... }` / `for _, v := range xs { ... }`
/// loop header bindings when `ironoak_hir` leaves `iter_var`/`iter_expr` empty.
fn parse_go_range_header(loop_slice: &str) -> Option<(Vec<String>, String)> {
    let after_for = loop_slice.trim_start().strip_prefix("for")?;
    if after_for
        .as_bytes()
        .first()
        .copied()
        .is_some_and(is_ident_continue)
    {
        return None;
    }
    let header = after_for.split('{').next()?.trim();
    let (lhs, rhs) = if let Some((l, r)) = header.split_once(":=") {
        (l.trim(), r.trim())
    } else if let Some((l, r)) = header.split_once('=') {
        (l.trim(), r.trim())
    } else {
        ("", header)
    };
    let after_range = rhs.strip_prefix("range")?;
    if after_range
        .as_bytes()
        .first()
        .copied()
        .is_some_and(is_ident_continue)
    {
        return None;
    }
    let coll = after_range.trim();
    if coll.is_empty() {
        return None;
    }
    let vars: Vec<String> = lhs
        .split(',')
        .map(str::trim)
        .filter(|v| !v.is_empty())
        .map(str::to_string)
        .collect();
    Some((vars, coll.to_string()))
}

/// Checks whether a C/C++ declaration LHS (`int *data;`, `wchar_t * const p = ...;`) has a
/// pointer `*` immediately preceding `var_name`.
fn is_c_ptr_declarator(decl_slice: &str, var_name: &str) -> bool {
    let lhs = decl_slice.split('=').next().unwrap_or(decl_slice);
    let Some(pos) = lhs.find(var_name) else {
        return false;
    };
    let mut prefix = lhs[..pos].trim_end();
    loop {
        let mut stripped = false;
        for qual in [
            "const",
            "volatile",
            "restrict",
            "__restrict",
            "__restrict__",
        ] {
            if let Some(rest) = prefix.strip_suffix(qual)
                && !rest
                    .as_bytes()
                    .last()
                    .copied()
                    .is_some_and(is_ident_continue)
            {
                prefix = rest.trim_end();
                stripped = true;
                break;
            }
        }
        if !stripped {
            break;
        }
    }
    prefix.ends_with('*')
}

pub(super) fn collect_stmt_idents(stmts: &[HirStmt], out: &mut Vec<String>) {
    for s in stmts {
        match s {
            HirStmt::VarDecl { init, .. } => {
                if let Some(e) = init {
                    collect_expr_idents(e, out);
                }
            }
            HirStmt::Assign { target, value, .. } => {
                collect_target_idents(target, out);
                collect_expr_idents(value, out);
            }
            HirStmt::Expr { expr, .. } => collect_expr_idents(expr, out),
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                collect_expr_idents(cond, out);
                collect_stmt_idents(then_body, out);
                collect_stmt_idents(else_body, out);
            }
            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => {
                collect_expr_idents(scrutinee, out);
                for a in arms {
                    for p in &a.patterns {
                        collect_expr_idents(p, out);
                    }
                    collect_stmt_idents(&a.body, out);
                }
                collect_stmt_idents(default, out);
            }
            HirStmt::Loop {
                init,
                cond,
                update,
                iter_expr,
                body,
                ..
            } => {
                if let Some(i) = init {
                    collect_stmt_idents(std::slice::from_ref(i), out);
                }
                if let Some(c) = cond {
                    collect_expr_idents(c, out);
                }
                if let Some(u) = update {
                    collect_stmt_idents(std::slice::from_ref(u), out);
                }
                if let Some(ie) = iter_expr {
                    collect_expr_idents(ie, out);
                }
                collect_stmt_idents(body, out);
            }
            HirStmt::Try {
                body,
                catches,
                finally,
                ..
            } => {
                collect_stmt_idents(body, out);
                for c in catches {
                    collect_stmt_idents(&c.body, out);
                }
                collect_stmt_idents(finally, out);
            }
            HirStmt::Return { value, .. } | HirStmt::Throw { value, .. } => {
                if let Some(v) = value {
                    collect_expr_idents(v, out);
                }
            }
            HirStmt::Block { stmts, .. } => collect_stmt_idents(stmts, out),
            HirStmt::LocalFn(hf) => collect_stmt_idents(&hf.body, out),
            HirStmt::Break { .. } | HirStmt::Continue { .. } => {}
        }
    }
}

fn collect_target_idents(target: &HirTarget, out: &mut Vec<String>) {
    match target {
        HirTarget::Ident(n) => out.push(n.clone()),
        HirTarget::Field { base, .. } => collect_expr_idents(base, out),
        HirTarget::Index { base, index } => {
            collect_expr_idents(base, out);
            collect_expr_idents(index, out);
        }
        HirTarget::Destructure(items) => {
            for item in items {
                collect_target_idents(item, out);
            }
        }
        HirTarget::Wildcard => {}
    }
}

fn collect_expr_idents(expr: &HirExpr, out: &mut Vec<String>) {
    match expr {
        HirExpr::Ident { name, .. } => out.push(name.clone()),
        HirExpr::Field { base, .. } => collect_expr_idents(base, out),
        HirExpr::Index { base, index, .. } => {
            collect_expr_idents(base, out);
            collect_expr_idents(index, out);
        }
        HirExpr::Unary { operand, .. }
        | HirExpr::Cast { expr: operand, .. }
        | HirExpr::AddressOf { expr: operand, .. }
        | HirExpr::Deref { expr: operand, .. } => collect_expr_idents(operand, out),
        HirExpr::Binary { left, right, .. } => {
            collect_expr_idents(left, out);
            collect_expr_idents(right, out);
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            collect_expr_idents(cond, out);
            collect_expr_idents(then_expr, out);
            collect_expr_idents(else_expr, out);
        }
        HirExpr::Call { callee, args, .. } => {
            collect_expr_idents(callee, out);
            for a in args {
                collect_expr_idents(&a.value, out);
            }
        }
        HirExpr::Template { parts, .. } => {
            for p in parts {
                if let HirTemplatePart::Expr(e) = p {
                    collect_expr_idents(e, out);
                }
            }
        }
        HirExpr::List { elements, .. } => {
            for e in elements {
                collect_expr_idents(e, out);
            }
        }
        HirExpr::Map { entries, .. } => {
            for (k, v) in entries {
                if let Some(ke) = k {
                    collect_expr_idents(ke, out);
                }
                collect_expr_idents(v, out);
            }
        }
        HirExpr::Closure { body, .. } => collect_stmt_idents(body, out),
        HirExpr::AssignExpr { target, value, .. } => {
            collect_target_idents(target, out);
            collect_expr_idents(value, out);
        }
        HirExpr::Lit { .. } | HirExpr::Raw { .. } => {}
    }
}
