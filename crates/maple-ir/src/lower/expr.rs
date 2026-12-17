//! Expression, unified `Place`, type-inference, and closure-capture lowering.
//!
//! Lowers all 17 [`ironoak_hir::HirExpr`] variants into MIR [`Operand`]s, [`Rvalue`]s,
//! and unified [`Place`] L-values, including PHP/Ruby backtick shell execution,
//! pre/post `++`/`--`, C++ `new T` / `new T[n]`, closures, casts, and union aliases.

use std::collections::HashSet;

use ironoak_hir::{
    BinOp, HirArg, HirExpr, HirFn, HirLiteral, HirParam, HirStmt, HirTarget, HirTemplatePart, Span,
    UnaryOp,
};

use crate::ir::{
    AllocKind, Callee, LocalId, MirInstKind, MirTerm, MirType, Operand, Place, Rvalue,
};

use super::lang_ops::recover_closure_params;
use super::preproc::{
    extract_new_array_dim, extract_sizeof_arg, is_ident_continue, is_ident_start, is_simple_ident,
    parse_c_literal_operand, parse_cpp_placement_new, strip_outer_parens,
};
use super::stmt::{LocalDecl, collect_stmt_idents};
use super::{
    FnBuilder, MAX_DEFINE_DEPTH, arithmetic_binop_type, is_route_registration_call, lower_literal,
    parse_mir_type, slice_span, span_tuple, unwrap_ruby_kw_arg, unwrap_ruby_scope_call,
    value_union_type,
};

impl<'m, 'a> FnBuilder<'m, 'a> {
    // -------------------------------------------------------------------------
    // Expression Lowering (all 17 `HirExpr` variants)
    // -------------------------------------------------------------------------

    pub(super) fn lower_expr(&mut self, expr: &HirExpr) -> Operand {
        match expr {
            HirExpr::Lit { value, span } => {
                if matches!(self.mctx.lang, "c" | "cpp")
                    && matches!(value, HirLiteral::Str(_))
                    && let Some(raw_wide) =
                        extract_c_wide_string_literal(slice_span(self.mctx.source, *span))
                {
                    return self.emit_wide_string_raw(raw_wide, span_tuple(*span));
                }
                if self.mctx.lang == "bash"
                    && let HirLiteral::Str(s) = value
                    && let Some(op) = self.try_expand_bash_interp(s, span_tuple(*span))
                {
                    return op;
                }
                lower_literal(value)
            }

            HirExpr::Ident { name, span } => self.lower_ident_expr(name, span_tuple(*span)),

            HirExpr::Field {
                base, field, span, ..
            } => {
                let place = self.lower_field_place(base, field, span_tuple(*span));
                Operand::Copy(place)
            }

            HirExpr::Index {
                base, index, span, ..
            } => {
                let base_place = self.lower_expr_as_place(base);
                let idx_op = self.lower_expr(index);
                let _ = span;
                Operand::Copy(Place::Index {
                    base: Box::new(base_place),
                    index: Box::new(idx_op),
                })
            }

            HirExpr::Unary { op, operand, span } => {
                let sp = span_tuple(*span);
                let inner = self.lower_expr(operand);
                let ty = match op {
                    UnaryOp::Not => MirType::Bool,
                    UnaryOp::Neg | UnaryOp::Plus | UnaryOp::BitNot => self.operand_type(&inner),
                };
                let tmp = self.alloc_temp(ty.clone(), sp);
                self.emit(
                    MirInstKind::Assign {
                        dest: tmp,
                        rvalue: Rvalue::UnaryOp {
                            op: *op,
                            operand: inner,
                            ty,
                        },
                    },
                    sp,
                );
                Operand::Copy(Place::Local(tmp))
            }

            HirExpr::Binary {
                op,
                left,
                right,
                span,
            } => self.lower_binary_expr(*op, left, right, span_tuple(*span)),

            HirExpr::Ternary {
                cond,
                then_expr,
                else_expr,
                span,
            } => {
                let sp = span_tuple(*span);
                let res_ty = self.infer_expr_type(then_expr);
                let res = self.alloc_temp(res_ty, sp);
                let then_bb = self.new_block();
                let else_bb = self.new_block();
                let join_bb = self.new_block();

                self.lower_cond_branch(cond, then_bb, else_bb);

                self.switch_to(then_bb);
                let tv = self.lower_expr(then_expr);
                self.emit(
                    MirInstKind::Assign {
                        dest: res,
                        rvalue: Rvalue::Use(tv),
                    },
                    span_tuple(then_expr.span()),
                );
                self.terminate(MirTerm::Goto(join_bb));

                self.switch_to(else_bb);
                let ev = self.lower_expr(else_expr);
                self.emit(
                    MirInstKind::Assign {
                        dest: res,
                        rvalue: Rvalue::Use(ev),
                    },
                    span_tuple(else_expr.span()),
                );
                self.terminate(MirTerm::Goto(join_bb));

                self.switch_to(join_bb);
                Operand::Copy(Place::Local(res))
            }

            HirExpr::Call {
                callee,
                args,
                is_new,
                span,
                ..
            } => self.lower_call_expr(callee, args, *is_new, span_tuple(*span)),

            HirExpr::Template { parts, span } => {
                let sp = span_tuple(*span);
                let mut ops = Vec::with_capacity(parts.len());
                for part in parts {
                    match part {
                        HirTemplatePart::Literal(s) => ops.push(Operand::ConstStr(s.clone())),
                        HirTemplatePart::Expr(e) => ops.push(self.lower_expr(e)),
                    }
                }
                let tmp = self.alloc_temp(MirType::Str, sp);
                self.emit(
                    MirInstKind::Assign {
                        dest: tmp,
                        rvalue: Rvalue::StringConcat(ops),
                    },
                    sp,
                );
                Operand::Copy(Place::Local(tmp))
            }

            HirExpr::List { elements, span } => {
                let sp = span_tuple(*span);
                let ops: Vec<Operand> = elements.iter().map(|e| self.lower_expr(e)).collect();
                let tmp = self.alloc_temp(MirType::Aggregate, sp);
                self.emit(
                    MirInstKind::Assign {
                        dest: tmp,
                        rvalue: Rvalue::ArrayLit(ops),
                    },
                    sp,
                );
                Operand::Copy(Place::Local(tmp))
            }

            HirExpr::Map { entries, span } => {
                let sp = span_tuple(*span);
                let mut pairs = Vec::with_capacity(entries.len());
                for (k, v) in entries {
                    let ko = k.as_ref().map(|ke| self.lower_expr(ke));
                    let vo = self.lower_expr(v);
                    pairs.push((ko, vo));
                }
                let tmp = self.alloc_temp(MirType::Aggregate, sp);
                self.emit(
                    MirInstKind::Assign {
                        dest: tmp,
                        rvalue: Rvalue::MapLit(pairs),
                    },
                    sp,
                );
                Operand::Copy(Place::Local(tmp))
            }

            HirExpr::Closure {
                params,
                body,
                is_async,
                span,
            } => self.lower_closure_expr(params, body, *is_async, *span, false),

            HirExpr::Cast { expr, ty, span } => {
                let sp = span_tuple(*span);
                let inner = self.lower_expr(expr);
                let src_ty = self.operand_type(&inner);
                let dst_ty = parse_mir_type(self.mctx.lang, ty);
                let tmp = self.alloc_temp(dst_ty.clone(), sp);
                self.emit(
                    MirInstKind::Assign {
                        dest: tmp,
                        rvalue: Rvalue::Cast {
                            operand: inner,
                            src_ty,
                            dst_ty,
                        },
                    },
                    sp,
                );
                Operand::Copy(Place::Local(tmp))
            }

            HirExpr::AddressOf { expr, span } => {
                if matches!(self.mctx.lang, "c" | "cpp")
                    && let HirExpr::Ident { name, .. } = expr.as_ref()
                    && self.lookup_local(name).is_none()
                    && self.resolve_enclosing_class_field(name).is_none()
                    && !self.mctx.global_by_name.contains_key(name)
                {
                    let resolved = self.resolve_define_callee(name, 0);
                    if self.mctx.known_fn_names.contains(&resolved) || resolved != *name {
                        return Operand::FnRef(resolved);
                    }
                }
                let sp = span_tuple(*span);
                let place = self.lower_expr_as_place(expr);
                let elem_bits = self
                    .place_type(&place)
                    .byte_width()
                    .filter(|&b| b > 0)
                    .and_then(|b| u8::try_from(b * 8).ok());
                let tmp = self.alloc_temp(MirType::Ptr { elem_bits }, sp);
                self.emit(
                    MirInstKind::Assign {
                        dest: tmp,
                        rvalue: Rvalue::AddrOf(place),
                    },
                    sp,
                );
                Operand::Copy(Place::Local(tmp))
            }

            HirExpr::Deref { expr, span } => {
                let sp = span_tuple(*span);
                let base_place = self.lower_expr_as_place(expr);
                let pointee_ty = self.place_type(&base_place).pointee_type();
                let tmp = self.alloc_temp(pointee_ty, sp);
                self.emit(
                    MirInstKind::Assign {
                        dest: tmp,
                        rvalue: Rvalue::Use(Operand::Copy(Place::Deref(Box::new(base_place)))),
                    },
                    sp,
                );
                Operand::Copy(Place::Local(tmp))
            }

            HirExpr::AssignExpr {
                target,
                op,
                value,
                span,
            } => self.lower_assign_common(target, *op, value, span_tuple(*span)),

            HirExpr::Raw { text, span } => self.lower_raw_expr(text, span_tuple(*span)),
        }
    }

    fn lower_closure_expr(
        &mut self,
        params: &[HirParam],
        body: &[HirStmt],
        is_async: bool,
        span: Span,
        promote_route: bool,
    ) -> Operand {
        let sp = span_tuple(span);
        let eff_params = recover_closure_params(self.mctx.lang, self.mctx.source, span, params);
        let idx = self.mctx.closure_counter;
        self.mctx.closure_counter += 1;
        let cname = format!("<closure#{idx}>");
        let qname = format!("{}::{cname}", self.qualified_name);
        let captures = self.collect_captured_locals(&eff_params, body);
        let annotations = if promote_route {
            vec!["@route".into()]
        } else {
            Vec::new()
        };
        let synthetic_fn = HirFn {
            name: cname,
            class_name: None,
            params: eff_params,
            return_ty: None,
            annotations,
            is_method: false,
            is_constructor: false,
            is_async,
            is_test: false,
            body: body.to_vec(),
            span,
        };
        self.mctx
            .lower_function_with_qname(&synthetic_fn, None, qname.clone());
        let tmp = self.alloc_temp(MirType::Ptr { elem_bits: None }, sp);
        self.callable_locals.insert(tmp);
        self.emit(
            MirInstKind::Assign {
                dest: tmp,
                rvalue: Rvalue::Closure {
                    fn_name: qname,
                    captures,
                },
            },
            sp,
        );
        Operand::Copy(Place::Local(tmp))
    }

    fn lower_binary_expr(
        &mut self,
        op: BinOp,
        left: &HirExpr,
        right: &HirExpr,
        sp: (u32, u32),
    ) -> Operand {
        // Short-circuit evaluation for `&&` and `||` in value position.
        // In JS/TS/Python/Ruby, `||` and `&&` are value-returning, preserving LHS/RHS value type.
        if matches!(op, BinOp::And | BinOp::Or) {
            let lv = self.lower_expr(left);
            let res_ty = if matches!(
                self.mctx.lang,
                "javascript" | "typescript" | "python" | "ruby"
            ) {
                value_union_type(self.operand_type(&lv), self.infer_expr_type(right))
            } else {
                MirType::Bool
            };
            let res = self.alloc_temp(res_ty, sp);
            self.emit(
                MirInstKind::Assign {
                    dest: res,
                    rvalue: Rvalue::Use(lv.clone()),
                },
                sp,
            );
            let rhs_bb = self.new_block();
            let join_bb = self.new_block();
            if op == BinOp::And {
                self.terminate(MirTerm::Branch {
                    cond: lv,
                    then_bb: rhs_bb,
                    else_bb: join_bb,
                    span: sp,
                });
            } else {
                self.terminate(MirTerm::Branch {
                    cond: lv,
                    then_bb: join_bb,
                    else_bb: rhs_bb,
                    span: sp,
                });
            }
            self.switch_to(rhs_bb);
            let rv = self.lower_expr(right);
            self.emit(
                MirInstKind::Assign {
                    dest: res,
                    rvalue: Rvalue::Use(rv),
                },
                sp,
            );
            self.terminate(MirTerm::Goto(join_bb));
            self.switch_to(join_bb);
            return Operand::Copy(Place::Local(res));
        }

        let lv = self.lower_expr(left);
        // Ruby & Python `str % arg` is printf-style string formatting, NOT integer modulo.
        if op == BinOp::Mod
            && matches!(self.mctx.lang, "ruby" | "python")
            && (matches!(lv, Operand::ConstStr(_)) || self.operand_type(&lv) == MirType::Str)
        {
            let fmt_args = match right {
                HirExpr::List { elements, .. } => {
                    elements.iter().map(|e| self.lower_expr(e)).collect()
                }
                HirExpr::Map { entries, .. } => {
                    entries.iter().map(|(_, v)| self.lower_expr(v)).collect()
                }
                _ => vec![self.lower_expr(right)],
            };
            let tmp = self.alloc_temp(MirType::Str, sp);
            self.emit(
                MirInstKind::Assign {
                    dest: tmp,
                    rvalue: Rvalue::Format {
                        fmt: lv,
                        args: fmt_args,
                    },
                },
                sp,
            );
            return Operand::Copy(Place::Local(tmp));
        }

        let rv = self.lower_expr(right);
        let ty = match op {
            BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::In
            | BinOp::NotIn
            | BinOp::Is
            | BinOp::IsNot
            | BinOp::RegexMatch
            | BinOp::RegexNotMatch => MirType::Bool,
            BinOp::Concat => MirType::Str,
            BinOp::NullCoalesce => value_union_type(self.operand_type(&lv), self.operand_type(&rv)),
            _ => arithmetic_binop_type(&lv, self.operand_type(&lv), &rv, self.operand_type(&rv)),
        };
        let tmp = self.alloc_temp(ty.clone(), sp);
        self.emit(
            MirInstKind::Assign {
                dest: tmp,
                rvalue: Rvalue::BinaryOp {
                    op,
                    left: lv,
                    right: rv,
                    ty,
                },
            },
            sp,
        );
        Operand::Copy(Place::Local(tmp))
    }

    pub(super) fn lower_ident_expr(&mut self, name: &str, sp: (u32, u32)) -> Operand {
        if matches!(self.mctx.lang, "php" | "php_only")
            && let Some(op) = self.try_lower_php_include_expr(name, sp)
        {
            return op;
        }
        if self.mctx.lang == "ruby" && name.starts_with(':') && name.len() > 1 {
            return Operand::ConstStr(name[1..].to_string());
        }
        if self.mctx.lang == "bash"
            && let Some(op) = self.lower_bash_ident(name, sp)
        {
            return op;
        }
        if let Some(id) = self.lookup_local(name) {
            return Operand::Copy(self.local_place(id));
        }
        if let Some(place) = self.resolve_enclosing_class_field(name) {
            return Operand::Copy(place);
        }
        // C/C++ `#define` macros expand before global lookup (preprocessor substitution).
        if matches!(self.mctx.lang, "c" | "cpp")
            && let Some(raw_wide) = self.resolve_define_wide_string(name, 0)
        {
            return self.emit_wide_string_raw(raw_wide, sp);
        }
        if self.mctx.defines.contains_key(name)
            && let Some(op) = self.lower_define_value(name, sp, 0)
        {
            return op;
        }
        if let Some(&gid) = self.mctx.global_by_name.get(name) {
            return Operand::Copy(Place::Global(gid));
        }
        if matches!(name, "NULL" | "nullptr" | "null" | "None" | "nil") {
            return Operand::ConstNull;
        }
        if name == "true" || name == "True" {
            return Operand::ConstBool(true);
        }
        if name == "false" || name == "False" {
            return Operand::ConstBool(false);
        }
        if self.mctx.known_fn_names.contains(name) {
            return Operand::FnRef(name.to_string());
        }
        // Implicitly bind unresolved identifiers (e.g. PHP superglobals `$_GET`, dynamic globals)
        // as module globals so every Place has a valid ID.
        let gid = self
            .mctx
            .register_global(name.to_string(), None, None, false, false, sp);
        Operand::Copy(Place::Global(gid))
    }

    fn lower_call_expr(
        &mut self,
        callee: &HirExpr,
        args: &[HirArg],
        is_new: bool,
        sp: (u32, u32),
    ) -> Operand {
        // Strictly unevaluated `sizeof(...)` per ISO C/C++ §6.5.3.4.
        if !is_new
            && let HirExpr::Ident { name, .. } = callee
            && name == "sizeof"
        {
            if args.len() > 1
                && let Some(raw_arg) =
                    extract_sizeof_arg(slice_span(self.mctx.source, Span::new(sp.0, sp.1)))
            {
                return self.lower_sizeof_text(raw_arg, sp);
            }
            return self.lower_sizeof_call(args, sp);
        }

        // Unwrap Ruby `Module::Expr` flat-CST wrapper calls (`ActiveRecord::Base.connection...`).
        if !is_new
            && self.mctx.lang == "ruby"
            && let Some(inner) = unwrap_ruby_scope_call(callee, args)
        {
            return self.lower_expr(inner);
        }

        // Constructor / `new` expression: emit `Alloc` + constructor call.
        if is_new {
            return self.lower_new_expr(callee, args, sp);
        }

        let is_route_reg =
            is_route_registration_call(self.mctx.lang, self.mctx.source, callee, args);
        let mir_callee = self.lower_callee(callee, sp);
        let mut lowered_args = Vec::with_capacity(args.len());
        let mut arg_names = Vec::with_capacity(args.len());
        for a in args {
            if self.mctx.lang == "ruby"
                && let Some((kw, val_expr)) = unwrap_ruby_kw_arg(a)
            {
                lowered_args.push(self.lower_expr(val_expr));
                arg_names.push(Some(kw.to_string()));
                continue;
            }
            if is_route_reg {
                match &a.value {
                    HirExpr::Closure {
                        params,
                        body,
                        is_async,
                        span,
                    } => {
                        lowered_args
                            .push(self.lower_closure_expr(params, body, *is_async, *span, true));
                        arg_names.push(a.name.clone());
                        continue;
                    }
                    HirExpr::Ident { name, .. } => {
                        self.mctx.route_handler_fns.insert(name.clone());
                    }
                    _ => {}
                }
            }
            lowered_args.push(self.lower_expr(&a.value));
            arg_names.push(a.name.clone());
        }
        let ret_ty = if matches!(self.mctx.lang, "javascript" | "typescript")
            && matches!(&mir_callee, Callee::Direct(n) if n == "String")
        {
            MirType::Str
        } else {
            MirType::Unknown
        };
        let ret_tmp = self.alloc_temp(ret_ty, sp);
        self.emit(
            MirInstKind::Call {
                dest: Some(ret_tmp),
                callee: mir_callee,
                args: lowered_args,
                arg_names,
                is_new: false,
            },
            sp,
        );
        Operand::Copy(Place::Local(ret_tmp))
    }

    fn lower_new_expr(&mut self, callee: &HirExpr, args: &[HirArg], sp: (u32, u32)) -> Operand {
        let raw_slice = slice_span(self.mctx.source, Span::new(sp.0, sp.1));

        // C++ placement `new (placement_ptr) Type`: evaluate & return `placement_ptr` directly
        // so the resulting pointer inherits the buffer's `AllocKind` (`Stack` / `Static` / etc.).
        if self.mctx.lang == "cpp"
            && let Some((open, close, placement_str, after_ty)) = parse_cpp_placement_new(raw_slice)
        {
            let p_norm = placement_str.trim().trim_start_matches(':');
            if matches!(p_norm, "nothrow" | "std::nothrow") {
                return self.lower_cpp_heap_new_from_text(after_ty, sp);
            }
            let csp = span_tuple(callee.span());
            if csp.0 > sp.0 + (open as u32) && csp.1 <= sp.0 + (close as u32) {
                return self.lower_expr(callee);
            }
            if let Some(op) = self.lower_c_expr_text(placement_str, sp, 0) {
                return op;
            }
        }

        // C++ `new T[n]` array allocation.
        if self.mctx.lang == "cpp"
            && let HirExpr::Index { base, index, .. } = callee
        {
            let elem_name = extract_callee_name(base);
            let elem_ty = parse_mir_type("cpp", &elem_name);
            let elem_bytes = elem_ty.byte_width().unwrap_or(1).max(1);
            let count = self.lower_expr(index);
            let elem_bits = elem_ty
                .byte_width()
                .filter(|&b| b > 0)
                .and_then(|b| u8::try_from(b * 8).ok());
            let dest = self.alloc_temp(MirType::Ptr { elem_bits }, sp);
            self.emit(
                MirInstKind::Assign {
                    dest,
                    rvalue: Rvalue::Alloc {
                        kind: AllocKind::NewArray,
                        count,
                        elem_bytes,
                        class_name: None,
                    },
                },
                sp,
            );
            return Operand::Copy(Place::Local(dest));
        }

        let class_name = extract_callee_name(callee);

        // Java / C# / Kotlin sized array allocation `new T[dim]` -> `Rvalue::Alloc(NewArray)`.
        if !matches!(self.mctx.lang, "c" | "cpp")
            && let Some(dim_str) = extract_new_array_dim(raw_slice)
        {
            let elem_ty = parse_mir_type(self.mctx.lang, &class_name);
            let elem_bytes = elem_ty.byte_width().unwrap_or(4).max(1);
            let elem_bits = elem_ty
                .byte_width()
                .filter(|&b| b > 0)
                .and_then(|b| u8::try_from(b * 8).ok());
            let count = if args.len() == 1 {
                self.lower_expr(&args[0].value)
            } else {
                self.lower_managed_dim_expr(dim_str, sp)
            };
            let dest = self.alloc_temp(MirType::Ptr { elem_bits }, sp);
            self.emit(
                MirInstKind::Assign {
                    dest,
                    rvalue: Rvalue::Alloc {
                        kind: AllocKind::NewArray,
                        count,
                        elem_bytes,
                        class_name: None,
                    },
                },
                sp,
            );
            return Operand::Copy(Place::Local(dest));
        }

        // Java / C# / Kotlin array initializer `new String[]{"a", "b"}` -> `Rvalue::ArrayLit`.
        if !matches!(self.mctx.lang, "c" | "cpp")
            && (class_name.contains('[') || matches!(callee, HirExpr::Index { .. }))
        {
            if args.len() == 1 && matches!(args[0].value, HirExpr::List { .. }) {
                return self.lower_expr(&args[0].value);
            }
            let ops: Vec<Operand> = args.iter().map(|a| self.lower_expr(&a.value)).collect();
            let tmp = self.alloc_temp(MirType::Aggregate, sp);
            self.emit(
                MirInstKind::Assign {
                    dest: tmp,
                    rvalue: Rvalue::ArrayLit(ops),
                },
                sp,
            );
            return Operand::Copy(Place::Local(tmp));
        }

        // C++ `new T[n]` when HIR encodes `T[n]` as a single callee string (e.g. `"char[n]"`).
        if self.mctx.lang == "cpp"
            && let Some(open) = class_name.find('[')
            && let Some(rel_close) = class_name[open + 1..].find(']')
        {
            let elem_str = class_name[..open].trim();
            let count_str = class_name[open + 1..open + 1 + rel_close].trim();
            let elem_ty = parse_mir_type("cpp", elem_str);
            let elem_bytes = elem_ty.byte_width().unwrap_or(1).max(1);
            let count = self
                .lower_c_expr_text(count_str, sp, 0)
                .unwrap_or(Operand::ConstInt(
                    1,
                    MirType::Int {
                        bits: 64,
                        signed: false,
                    },
                ));
            let elem_bits = elem_ty
                .byte_width()
                .filter(|&b| b > 0)
                .and_then(|b| u8::try_from(b * 8).ok());
            let dest = self.alloc_temp(MirType::Ptr { elem_bits }, sp);
            self.emit(
                MirInstKind::Assign {
                    dest,
                    rvalue: Rvalue::Alloc {
                        kind: AllocKind::NewArray,
                        count,
                        elem_bytes,
                        class_name: None,
                    },
                },
                sp,
            );
            return Operand::Copy(Place::Local(dest));
        }

        // C++ scalar `new int(5)` / `new char`.
        if self.mctx.lang == "cpp" {
            let parsed = parse_mir_type("cpp", &class_name);
            if matches!(
                parsed,
                MirType::Int { .. } | MirType::Float { .. } | MirType::Bool | MirType::Ptr { .. }
            ) {
                let elem_bytes = parsed.byte_width().unwrap_or(1).max(1);
                let elem_bits = parsed
                    .byte_width()
                    .filter(|&b| b > 0)
                    .and_then(|b| u8::try_from(b * 8).ok());
                let dest = self.alloc_temp(MirType::Ptr { elem_bits }, sp);
                self.emit(
                    MirInstKind::Assign {
                        dest,
                        rvalue: Rvalue::Alloc {
                            kind: AllocKind::NewScalar,
                            count: Operand::ConstInt(
                                1,
                                MirType::Int {
                                    bits: 64,
                                    signed: false,
                                },
                            ),
                            elem_bytes,
                            class_name: None,
                        },
                    },
                    sp,
                );
                if let Some(first_arg) = args.first() {
                    let init_v = self.lower_expr(&first_arg.value);
                    self.emit(
                        MirInstKind::Store {
                            place: Place::Deref(Box::new(Place::Local(dest))),
                            value: init_v,
                        },
                        sp,
                    );
                }
                return Operand::Copy(Place::Local(dest));
            }
        }

        // Object allocation + constructor invocation.
        let obj_tmp = self.alloc_temp(MirType::Aggregate, sp);
        self.emit(
            MirInstKind::Assign {
                dest: obj_tmp,
                rvalue: Rvalue::Alloc {
                    kind: AllocKind::Object,
                    count: Operand::ConstInt(
                        1,
                        MirType::Int {
                            bits: 64,
                            signed: false,
                        },
                    ),
                    elem_bytes: 0,
                    class_name: (!class_name.is_empty()).then_some(class_name.clone()),
                },
            },
            sp,
        );

        let lowered_args: Vec<Operand> = args.iter().map(|a| self.lower_expr(&a.value)).collect();
        let arg_names: Vec<Option<String>> = args.iter().map(|a| a.name.clone()).collect();
        let simple_cls = class_name
            .rsplit(&[':', '.', '\\'][..])
            .next()
            .unwrap_or(&class_name);
        let ctor_method = self
            .mctx
            .class_ctors
            .get(simple_cls)
            .and_then(|q| q.rsplit("::").next())
            .unwrap_or(match self.mctx.lang {
                "php" | "php_only" => "__construct",
                "python" => "__init__",
                "javascript" | "typescript" => "constructor",
                _ => simple_cls,
            })
            .to_string();

        self.emit(
            MirInstKind::Call {
                dest: None,
                callee: Callee::Method {
                    receiver: Operand::Copy(Place::Local(obj_tmp)),
                    method: ctor_method,
                },
                args: lowered_args,
                arg_names,
                is_new: true,
            },
            sp,
        );
        Operand::Copy(Place::Local(obj_tmp))
    }

    fn lower_callee(&mut self, callee: &HirExpr, _sp: (u32, u32)) -> Callee {
        match callee {
            HirExpr::Ident { name, .. } => {
                // Local function pointer / closure / callback parameter -> Indirect call.
                if let Some(id) = self.lookup_local(name) {
                    return Callee::Indirect(Operand::Copy(self.local_place(id)));
                }
                // Check enclosing class field (callable field).
                if let Some(place) = self.resolve_enclosing_class_field(name) {
                    return Callee::Indirect(Operand::Copy(place));
                }
                // Check `#define` alias (e.g. `#define SYSTEM system`, `#define FOPEN fopen`).
                let resolved = self.resolve_define_callee(name, 0);
                // Check if global variable (and NOT a defined function).
                if !self.mctx.known_fn_names.contains(&resolved)
                    && let Some(&gid) = self.mctx.global_by_name.get(&resolved)
                {
                    return Callee::Indirect(Operand::Copy(Place::Global(gid)));
                }
                Callee::Direct(resolved)
            }
            HirExpr::Field { base, field, .. } => {
                let recv = self.lower_expr(base);
                Callee::Method {
                    receiver: recv,
                    method: field.clone(),
                }
            }
            // C function pointer invocation `(*funcPtr)(args)`.
            HirExpr::Deref { expr, .. } => {
                let fp = self.lower_expr(expr);
                Callee::Indirect(fp)
            }
            other => {
                let op = self.lower_expr(other);
                Callee::Indirect(op)
            }
        }
    }

    fn lower_raw_expr(&mut self, text: &str, sp: (u32, u32)) -> Operand {
        let trimmed = text.trim();

        // PHP / Ruby backtick shell-execution syntax: `` `...` `` -> `shell_exec(...)`.
        if matches!(self.mctx.lang, "php" | "php_only" | "ruby")
            && trimmed.len() >= 2
            && trimmed.starts_with('`')
            && trimmed.ends_with('`')
        {
            let inner = &trimmed[1..trimmed.len() - 1];
            return self.lower_backtick_shell_exec(inner, sp);
        }
        if matches!(self.mctx.lang, "php" | "php_only")
            && let Some(op) = self.try_lower_php_include_expr(trimmed, sp)
        {
            return op;
        }

        // Pre/post increment/decrement fallback when an upstream grammar emits `x++`/`++x`/`x--`/`--x` as Raw.
        if let Some(op) = self.try_lower_inc_dec_raw(trimmed, sp) {
            return op;
        }

        if self.mctx.lang == "bash"
            && let Some(op) = self.try_expand_bash_interp(trimmed, sp)
        {
            return op;
        }
        if let Some(arg) = extract_sizeof_arg(trimmed) {
            return self.lower_sizeof_text(arg, sp);
        }
        if matches!(self.mctx.lang, "c" | "cpp")
            && let Some(raw_wide) = extract_c_wide_string_literal(trimmed)
        {
            return self.emit_wide_string_raw(raw_wide, sp);
        }
        if let Some(op) = parse_c_literal_operand(trimmed) {
            return op;
        }
        let tmp = self.alloc_temp(MirType::Unknown, sp);
        self.emit(
            MirInstKind::Assign {
                dest: tmp,
                rvalue: Rvalue::RawExpr(trimmed.to_string()),
            },
            sp,
        );
        Operand::Copy(Place::Local(tmp))
    }

    /// Lowers PHP / Ruby backtick shell-execution syntax (`` `...` ``) into a direct
    /// `shell_exec(arg)` call, expanding interpolated `$var` / `{$var}` / `${var}` / `#{var}`
    /// segments into `Rvalue::StringConcat` when present or `Operand::ConstStr` when literal.
    fn lower_backtick_shell_exec(&mut self, inner: &str, sp: (u32, u32)) -> Operand {
        let mut parts: Vec<Operand> = Vec::new();
        let mut has_interp = false;
        let bytes = inner.as_bytes();
        let len = bytes.len();
        let mut i = 0;
        let mut lit_start = 0;

        while i < len {
            if bytes[i] == b'\\' && i + 1 < len {
                i += 2;
                continue;
            }
            // Ruby `#{var}` interpolation inside backticks.
            if self.mctx.lang == "ruby"
                && bytes[i] == b'#'
                && i + 1 < len
                && bytes[i + 1] == b'{'
                && let Some(rel_close) = inner[i + 2..].find('}')
            {
                let expr_str = inner[i + 2..i + 2 + rel_close].trim();
                if !expr_str.is_empty() && is_simple_ident(expr_str) {
                    if i > lit_start {
                        parts.push(Operand::ConstStr(inner[lit_start..i].to_string()));
                    }
                    let var_op = self.lower_ident_expr(expr_str, sp);
                    parts.push(var_op);
                    has_interp = true;
                    i = i + 2 + rel_close + 1;
                    lit_start = i;
                    continue;
                }
            }
            // PHP `{$var}` interpolation inside backticks.
            if bytes[i] == b'{'
                && i + 1 < len
                && bytes[i + 1] == b'$'
                && let Some(rel_close) = inner[i + 2..].find('}')
            {
                let name = inner[i + 2..i + 2 + rel_close].trim();
                if is_simple_ident(name) {
                    if i > lit_start {
                        parts.push(Operand::ConstStr(inner[lit_start..i].to_string()));
                    }
                    let var_op = self.lower_dollar_var_ident(name, sp);
                    parts.push(var_op);
                    has_interp = true;
                    i = i + 2 + rel_close + 1;
                    lit_start = i;
                    continue;
                }
            }
            // `$var` or `${var}` interpolation inside backticks.
            if bytes[i] == b'$' {
                let mut j = i + 1;
                let braced = j < len && bytes[j] == b'{';
                if braced {
                    j += 1;
                }
                let name_start = j;
                if j < len && is_ident_start(bytes[j]) {
                    while j < len && is_ident_continue(bytes[j]) {
                        j += 1;
                    }
                    if !braced || (j < len && bytes[j] == b'}') {
                        let name = &inner[name_start..j];
                        if i > lit_start {
                            parts.push(Operand::ConstStr(inner[lit_start..i].to_string()));
                        }
                        let var_op = self.lower_dollar_var_ident(name, sp);
                        parts.push(var_op);
                        has_interp = true;
                        i = if braced { j + 1 } else { j };
                        lit_start = i;
                        continue;
                    }
                }
            }
            i += 1;
        }

        let inner_operand = if !has_interp {
            Operand::ConstStr(inner.to_string())
        } else {
            if lit_start < len {
                parts.push(Operand::ConstStr(inner[lit_start..].to_string()));
            }
            let concat_tmp = self.alloc_temp(MirType::Str, sp);
            self.emit(
                MirInstKind::Assign {
                    dest: concat_tmp,
                    rvalue: Rvalue::StringConcat(parts),
                },
                sp,
            );
            Operand::Copy(Place::Local(concat_tmp))
        };

        let ret_tmp = self.alloc_temp(MirType::Str, sp);
        self.emit(
            MirInstKind::Call {
                dest: Some(ret_tmp),
                callee: Callee::Direct("shell_exec".to_string()),
                args: vec![inner_operand],
                arg_names: vec![None],
                is_new: false,
            },
            sp,
        );
        Operand::Copy(Place::Local(ret_tmp))
    }

    /// Resolves a `$name` variable reference inside PHP/Ruby backtick interpolation,
    /// keeping PHP superglobals (`$_GET`, `$_POST`, etc.) prefixed with `$` while resolving
    /// ordinary locals/globals under their normalized name.
    fn lower_dollar_var_ident(&mut self, name: &str, sp: (u32, u32)) -> Operand {
        if self.lookup_local(name).is_some() {
            return self.lower_ident_expr(name, sp);
        }
        let dollar_name = format!("${name}");
        if self.lookup_local(&dollar_name).is_some()
            || self.mctx.global_by_name.contains_key(&dollar_name)
            || matches!(
                dollar_name.as_str(),
                "$_GET"
                    | "$_POST"
                    | "$_REQUEST"
                    | "$_COOKIE"
                    | "$_SERVER"
                    | "$_FILES"
                    | "$_SESSION"
                    | "$_ENV"
                    | "$GLOBALS"
            )
        {
            return self.lower_ident_expr(&dollar_name, sp);
        }
        self.lower_ident_expr(name, sp)
    }

    /// Lowers raw pre/post increment/decrement expressions (`++x`, `x++`, `--x`, `x--`)
    /// while preserving the target local's exact `MirType` on `Rvalue::BinaryOp`.
    fn try_lower_inc_dec_raw(&mut self, trimmed: &str, sp: (u32, u32)) -> Option<Operand> {
        let (is_prefix, bin_op, target_str) = if let Some(rest) = trimmed.strip_prefix("++") {
            (true, BinOp::Add, rest.trim())
        } else if let Some(rest) = trimmed.strip_prefix("--") {
            (true, BinOp::Sub, rest.trim())
        } else if let Some(rest) = trimmed.strip_suffix("++") {
            (false, BinOp::Add, rest.trim())
        } else {
            let rest = trimmed.strip_suffix("--")?;
            (false, BinOp::Sub, rest.trim())
        };

        if !is_simple_ident(target_str) {
            return None;
        }
        let target = HirTarget::Ident(target_str.to_string());
        let place = self.lower_target_place(&target, sp);
        let target_ty = self.place_type(&place);
        let one_ty = if target_ty.is_int() {
            target_ty.clone()
        } else {
            MirType::Int {
                bits: 64,
                signed: true,
            }
        };

        let old_val = if !is_prefix {
            let saved = self.alloc_temp(target_ty.clone(), sp);
            self.emit(
                MirInstKind::Assign {
                    dest: saved,
                    rvalue: Rvalue::Use(Operand::Copy(place.clone())),
                },
                sp,
            );
            Some(Operand::Copy(Place::Local(saved)))
        } else {
            None
        };

        let updated = self.alloc_temp(target_ty.clone(), sp);
        self.emit(
            MirInstKind::Assign {
                dest: updated,
                rvalue: Rvalue::BinaryOp {
                    op: bin_op,
                    left: Operand::Copy(place.clone()),
                    right: Operand::ConstInt(1, one_ty),
                    ty: target_ty,
                },
            },
            sp,
        );
        let updated_op = Operand::Copy(Place::Local(updated));
        self.emit(
            MirInstKind::Store {
                place,
                value: updated_op.clone(),
            },
            sp,
        );
        Some(old_val.unwrap_or(updated_op))
    }

    // -------------------------------------------------------------------------
    // Unified Place Construction (Locals, Refs, Fields, Unions, Derefs, Indices)
    // -------------------------------------------------------------------------

    pub(super) fn local_place(&self, id: LocalId) -> Place {
        if self.locals[id.index()].is_ref_param {
            Place::Deref(Box::new(Place::Local(id)))
        } else {
            Place::Local(id)
        }
    }

    pub(super) fn resolve_enclosing_class_field(&self, name: &str) -> Option<Place> {
        let cls = self.class_name.as_deref()?;
        let this_id = self.this_local?;
        let fields = self.mctx.class_fields.get(cls)?;
        if fields.contains(name) {
            Some(Place::Field {
                base: Box::new(Place::Local(this_id)),
                field: name.to_string(),
            })
        } else {
            None
        }
    }

    pub(super) fn lower_target_place(&mut self, target: &HirTarget, sp: (u32, u32)) -> Place {
        match target {
            HirTarget::Ident(name) => {
                if let Some(id) = self.lookup_local(name) {
                    return self.local_place(id);
                }
                if let Some(place) = self.resolve_enclosing_class_field(name) {
                    return place;
                }
                if let Some(&gid) = self.mctx.global_by_name.get(name) {
                    return Place::Global(gid);
                }
                // In dynamically-scoped languages (Python, PHP, Ruby, Bash), bare assignment
                // creates a new local variable if not already declared in scope.
                if self.is_module_fn {
                    let gid = self
                        .mctx
                        .register_global(name.clone(), None, None, false, false, sp);
                    Place::Global(gid)
                } else {
                    let id = self.alloc_local(LocalDecl {
                        name: name.clone(),
                        ty: MirType::Unknown,
                        type_name: None,
                        is_param: false,
                        is_ref_param: false,
                        is_const: false,
                        is_union: false,
                        stack_array_len: None,
                        span: sp,
                    });
                    self.bind_name(name, id);
                    Place::Local(id)
                }
            }
            HirTarget::Field { base, field } => self.lower_field_place(base, field, sp),
            HirTarget::Index { base, index } => {
                let bp = self.lower_expr_as_place(base);
                let idx = self.lower_expr(index);
                Place::Index {
                    base: Box::new(bp),
                    index: Box::new(idx),
                }
            }
            HirTarget::Destructure(_) | HirTarget::Wildcard => {
                let tmp = self.alloc_temp(MirType::Unknown, sp);
                Place::Local(tmp)
            }
        }
    }

    pub(super) fn lower_expr_as_place(&mut self, expr: &HirExpr) -> Place {
        let sp = span_tuple(expr.span());
        match expr {
            HirExpr::Ident { name, .. } => {
                if let Some(id) = self.lookup_local(name) {
                    return self.local_place(id);
                }
                if let Some(place) = self.resolve_enclosing_class_field(name) {
                    return place;
                }
                if let Some(&gid) = self.mctx.global_by_name.get(name) {
                    return Place::Global(gid);
                }
                let gid = self
                    .mctx
                    .register_global(name.clone(), None, None, false, false, sp);
                Place::Global(gid)
            }
            HirExpr::Field { base, field, .. } => self.lower_field_place(base, field, sp),
            HirExpr::Index { base, index, .. } => {
                let bp = self.lower_expr_as_place(base);
                let idx = self.lower_expr(index);
                Place::Index {
                    base: Box::new(bp),
                    index: Box::new(idx),
                }
            }
            HirExpr::Deref { expr: inner, .. } => {
                let ip = self.lower_expr_as_place(inner);
                Place::Deref(Box::new(ip))
            }
            other => {
                let val = self.lower_expr(other);
                let ty = self.operand_type(&val);
                let tmp = self.alloc_temp(ty, sp);
                self.emit(
                    MirInstKind::Assign {
                        dest: tmp,
                        rvalue: Rvalue::Use(val),
                    },
                    sp,
                );
                Place::Local(tmp)
            }
        }
    }

    fn lower_field_place(&mut self, base: &HirExpr, field: &str, _sp: (u32, u32)) -> Place {
        let base_place = self.lower_expr_as_place(base);
        if self.is_place_union(&base_place) {
            let storage = if matches!(self.place_type(&base_place), MirType::Ptr { .. }) {
                Place::Deref(Box::new(base_place))
            } else {
                base_place
            };
            return Place::UnionAlias(Box::new(storage));
        }
        Place::Field {
            base: Box::new(base_place),
            field: field.to_string(),
        }
    }

    fn is_place_union(&self, place: &Place) -> bool {
        match place {
            Place::Local(id) => self.locals[id.index()].is_union,
            Place::Global(gid) => self.mctx.globals[gid.index()].is_union,
            Place::Deref(inner) | Place::Index { base: inner, .. } => self.is_place_union(inner),
            Place::UnionAlias(_) | Place::Field { .. } => false,
        }
    }

    // -------------------------------------------------------------------------
    // Type Inference & Capture Helpers
    // -------------------------------------------------------------------------

    pub(super) fn place_type(&self, place: &Place) -> MirType {
        match place {
            Place::Local(id) => self.locals[id.index()].ty.clone(),
            Place::Global(gid) => self.mctx.globals[gid.index()].ty.clone(),
            Place::Deref(inner) => {
                // For a reference local, `Deref(Local(r))` has `r`'s logical referent type.
                if let Place::Local(id) = inner.as_ref()
                    && self.locals[id.index()].is_ref_param
                {
                    return self.locals[id.index()].ty.clone();
                }
                self.place_type(inner).pointee_type()
            }
            Place::Index { base, .. } => self.place_type(base).pointee_type(),
            Place::Field { base, field } => {
                if let Place::Local(id) = base.as_ref()
                    && let Some(ref cls_name) = self.locals[id.index()].type_name
                {
                    let simple_cls = cls_name
                        .rsplit(&[':', '.', '\\'][..])
                        .next()
                        .unwrap_or(cls_name)
                        .trim_end_matches(&['*', '&', ' '][..]);
                    if let Some(ft) = self
                        .mctx
                        .class_field_types
                        .get(simple_cls)
                        .and_then(|m| m.get(field))
                    {
                        return ft.clone();
                    }
                }
                MirType::Unknown
            }
            Place::UnionAlias(_) => MirType::Unknown,
        }
    }

    pub(super) fn operand_type(&self, op: &Operand) -> MirType {
        match op {
            Operand::Copy(p) => self.place_type(p),
            Operand::ConstInt(_, ty) | Operand::ConstFloat(_, ty) => ty.clone(),
            Operand::ConstBool(_) => MirType::Bool,
            Operand::ConstStr(_) | Operand::ConstRegex { .. } => MirType::Str,
            Operand::ConstNull | Operand::FnRef(_) => MirType::Ptr { elem_bits: None },
        }
    }

    pub(super) fn infer_expr_type(&self, expr: &HirExpr) -> MirType {
        match expr {
            HirExpr::Lit { value, .. } => match value {
                HirLiteral::Int(_) => MirType::Int {
                    bits: 64,
                    signed: true,
                },
                HirLiteral::Float(_) => MirType::Float { bits: 64 },
                HirLiteral::Bool(_) => MirType::Bool,
                HirLiteral::Str(_) | HirLiteral::Regex { .. } => MirType::Str,
                HirLiteral::Null => MirType::Ptr { elem_bits: None },
            },
            HirExpr::Ident { name, .. } => {
                if let Some(id) = self.lookup_local(name) {
                    return self.locals[id.index()].ty.clone();
                }
                if let Some(&gid) = self.mctx.global_by_name.get(name) {
                    return self.mctx.globals[gid.index()].ty.clone();
                }
                MirType::Unknown
            }
            HirExpr::Cast { ty, .. } => parse_mir_type(self.mctx.lang, ty),
            HirExpr::Template { .. } => MirType::Str,
            HirExpr::List { .. } | HirExpr::Map { .. } => MirType::Aggregate,
            HirExpr::AddressOf { .. } | HirExpr::Closure { .. } => MirType::Ptr { elem_bits: None },
            HirExpr::Deref { expr: inner, .. } => self.infer_expr_type(inner).pointee_type(),
            HirExpr::Unary {
                op: UnaryOp::Not, ..
            } => MirType::Bool,
            HirExpr::Binary {
                op, left, right, ..
            } => match op {
                BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::In
                | BinOp::NotIn
                | BinOp::Is
                | BinOp::IsNot
                | BinOp::RegexMatch
                | BinOp::RegexNotMatch => MirType::Bool,
                BinOp::And | BinOp::Or => {
                    if matches!(
                        self.mctx.lang,
                        "javascript" | "typescript" | "python" | "ruby"
                    ) {
                        value_union_type(self.infer_expr_type(left), self.infer_expr_type(right))
                    } else {
                        MirType::Bool
                    }
                }
                BinOp::NullCoalesce => {
                    value_union_type(self.infer_expr_type(left), self.infer_expr_type(right))
                }
                BinOp::Concat => MirType::Str,
                _ => self.infer_expr_type(left),
            },
            _ => MirType::Unknown,
        }
    }

    fn emit_wide_string_raw(&mut self, raw_wide: String, sp: (u32, u32)) -> Operand {
        let tmp = self.alloc_temp(MirType::Str, sp);
        self.emit(
            MirInstKind::Assign {
                dest: tmp,
                rvalue: Rvalue::RawExpr(raw_wide),
            },
            sp,
        );
        Operand::Copy(Place::Local(tmp))
    }

    fn resolve_define_wide_string(&self, name: &str, depth: usize) -> Option<String> {
        if depth >= MAX_DEFINE_DEPTH {
            return None;
        }
        let raw = self.mctx.defines.get(name)?;
        let val = strip_outer_parens(raw.trim());
        if let Some(wide) = extract_c_wide_string_literal(val) {
            return Some(wide);
        }
        is_simple_ident(val)
            .then(|| self.resolve_define_wide_string(val, depth + 1))
            .flatten()
    }

    pub(super) fn collect_captured_locals(
        &self,
        params: &[HirParam],
        body: &[HirStmt],
    ) -> Vec<LocalId> {
        let param_names: HashSet<&str> = params.iter().map(|p| p.name.as_str()).collect();
        let mut referenced = Vec::new();
        collect_stmt_idents(body, &mut referenced);

        let mut seen = HashSet::new();
        let mut captures = Vec::new();
        for name in referenced {
            if param_names.contains(name.as_str()) {
                continue;
            }
            if let Some(id) = self.lookup_local(&name)
                && seen.insert(id)
            {
                captures.push(id);
            }
        }
        captures
    }
}

pub(super) fn extract_c_wide_string_literal(raw: &str) -> Option<String> {
    let t = strip_outer_parens(raw.trim());
    (t.len() >= 3
        && t.ends_with('"')
        && ["L\"", "u\"", "U\"", "LR\"", "uR\"", "UR\""]
            .iter()
            .any(|p| t.starts_with(p)))
    .then(|| t.to_string())
}

fn extract_callee_name(callee: &HirExpr) -> String {
    match callee {
        HirExpr::Ident { name, .. } => name.clone(),
        HirExpr::Field { base, field, .. } => {
            let prefix = extract_callee_name(base);
            if prefix.is_empty() {
                field.clone()
            } else {
                format!("{prefix}.{field}")
            }
        }
        HirExpr::Raw { text, .. } => text.trim().to_string(),
        _ => String::new(),
    }
}
