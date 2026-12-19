//! Independent PC-Indexed Flat HIR Compiler (`maple-oracle` Step 2A).
//!
//! Compiles `&'a [HirStmt]` directly into a flat instruction stream [`FlatBody<'a>`]
//! with zero AST cloning and zero dependency on `maple-prover`.
//!
//! Supports:
//! - Forward & backward `goto` / `label` (unresolved labels compile fail-closed to `Halt`).
//! - `switch` / `match` with explicit `arm.falls_through` semantics and `HirExpr::Range` patterns.
//! - `while`, `for`, `do-while`, `for-in`, plus `break` / `continue` (including labeled targets).
//! - `try` (including `Try.resources`), `catch`, and `finally`.
//! - `ScopedResource` (`with`, `using`, `lock`, `synchronized`, `fixed`).
//! - LIFO `Defer` (Go / Swift) and fail-closed `Spawn`.

use std::collections::HashMap;

use ironoak_hir::{HirExpr, HirStmt, HirTarget, Span};

/// One target arm inside a compiled [`FlatOp::SwitchDispatch`].
#[derive(Debug)]
pub(crate) struct SwitchArmTarget<'a> {
    pub patterns: &'a [HirExpr],
    pub target_pc: usize,
}

/// Single flat instruction in [`FlatBody<'a>`].
#[derive(Debug)]
pub(crate) enum FlatOp<'a> {
    /// If the `#ifdef/#else` constraint at `span` conflicts with `pp_committed`,
    /// skip directly to `skip_pc`.
    PpGuard { span: Span, skip_pc: usize },
    /// Execute a single non-control-flow statement (`VarDecl`, `Assign`, `Expr`).
    ExecStmt(&'a HirStmt),
    /// Unconditional control transfer (`break`, `continue`, or internal edge).
    /// When `span` is `Some`, checks `#ifdef/#else` constraints and skips the jump on conflict.
    Jump { target: usize, span: Option<Span> },
    /// Label-based jump (`goto label;`), resolved via [`FlatBody::labels`] (fail-closed `Halt` if missing).
    JumpLabel { label: &'a str, span: Span },
    /// Evaluate `cond`; if false jump to `false_pc`; if `Unknown` halt.
    /// If `#ifdef/#else` at `span` conflicts, skip the entire `if/else` to `skip_pc`.
    BranchIfFalse {
        cond: &'a HirExpr,
        false_pc: usize,
        skip_pc: usize,
        span: Span,
    },
    /// Evaluate `scrutinee` and jump to the first matching arm (or `default_pc`).
    /// If `#ifdef/#else` at `span` conflicts, skip the entire `switch` to `end_pc`.
    SwitchDispatch {
        scrutinee: &'a HirExpr,
        arms: Vec<SwitchArmTarget<'a>>,
        default_pc: usize,
        end_pc: usize,
        span: Span,
    },
    /// Push a `LoopFrame` for a `while`, `for`, or `do-while` loop.
    LoopEnter {
        loop_id: usize,
        start_pc: usize,
        end_pc: usize,
        pp_span: Option<Span>,
    },
    /// Pre-test loop check (`while` / `for`).
    LoopCheck {
        loop_id: usize,
        cond: Option<&'a HirExpr>,
        start_pc: usize,
        end_pc: usize,
    },
    /// Post-test loop check (`do-while`).
    DoWhileCheck {
        loop_id: usize,
        cond: Option<&'a HirExpr>,
        body_pc: usize,
        end_pc: usize,
    },
    /// Initialize a `for-in` loop from `iter_expr` (or jump to `end_pc` if not iterable).
    ForInInit {
        loop_id: usize,
        iter_expr: &'a HirExpr,
        start_pc: usize,
        end_pc: usize,
        span: Span,
        pp_span: Option<Span>,
    },
    /// Advance a `for-in` loop to the next item and bind `var_name`, or exit to `end_pc`.
    ForInNext {
        loop_id: usize,
        var_name: Option<&'a str>,
        end_pc: usize,
    },
    /// Enter a `try` exception/finally region spanning `[region_start_pc, after_pc)`.
    TryEnter {
        try_id: usize,
        region_start_pc: usize,
        catch_pc: Option<usize>,
        finally_pc: Option<usize>,
        after_pc: usize,
        pp_span: Option<Span>,
    },
    /// Normal completion of a `try` body.
    TryBodyEnd { try_id: usize, after_pc: usize },
    /// Normal completion of a `catch` body.
    TryCatchEnd { try_id: usize, after_pc: usize },
    /// Normal completion of a `finally` body (resumes any pending abrupt completion).
    TryFinallyEnd { try_id: usize },
    /// Push `body` onto the current function frame's LIFO `defers` stack.
    PushDefer { body: &'a [HirStmt], span: Span },
    /// Return from the current function (unwinding `finally` blocks and LIFO `defers`).
    Return {
        value: Option<&'a HirExpr>,
        span: Span,
    },
    /// Throw an exception (unwinding `catch`/`finally` blocks and LIFO `defers`).
    Throw { span: Span },
    /// Fail-closed halt (`Spawn`, unresolved `goto`, or invalid jump target).
    Halt { span: Option<Span> },
}

/// Compiled PC-indexed flat representation of a statement sequence.
#[derive(Debug)]
pub(crate) struct FlatBody<'a> {
    pub ops: Vec<FlatOp<'a>>,
    pub labels: HashMap<&'a str, usize>,
}

struct JumpTargetGroup<'a> {
    label: Option<&'a str>,
    fixups: Vec<usize>,
}

struct BodyCompiler<'a> {
    ops: Vec<FlatOp<'a>>,
    labels: HashMap<&'a str, usize>,
    break_stack: Vec<JumpTargetGroup<'a>>,
    continue_stack: Vec<JumpTargetGroup<'a>>,
    pending_label: Option<&'a str>,
    next_loop_id: usize,
    next_try_id: usize,
}

/// Compiles a borrowed `&'a [HirStmt]` body into a flat PC-indexed [`FlatBody<'a>`].
pub(crate) fn compile_body<'a>(stmts: &'a [HirStmt]) -> FlatBody<'a> {
    let mut compiler = BodyCompiler {
        ops: Vec::with_capacity(stmts.len().saturating_mul(2)),
        labels: HashMap::new(),
        break_stack: Vec::new(),
        continue_stack: Vec::new(),
        pending_label: None,
        next_loop_id: 0,
        next_try_id: 0,
    };
    compiler.lower_stmts(stmts);
    FlatBody {
        ops: compiler.ops,
        labels: compiler.labels,
    }
}

impl<'a> BodyCompiler<'a> {
    fn emit(&mut self, op: FlatOp<'a>) -> usize {
        let idx = self.ops.len();
        self.ops.push(op);
        idx
    }

    fn patch_jump(&mut self, op_idx: usize, target_pc: usize) {
        match &mut self.ops[op_idx] {
            FlatOp::Jump { target, .. } => *target = target_pc,
            FlatOp::PpGuard { skip_pc, .. } => *skip_pc = target_pc,
            _ => {}
        }
    }

    fn patch_group(&mut self, group: JumpTargetGroup<'a>, target_pc: usize) {
        for op_idx in group.fixups {
            self.patch_jump(op_idx, target_pc);
        }
    }

    fn lower_stmts(&mut self, stmts: &'a [HirStmt]) {
        for stmt in stmts {
            self.lower_stmt(stmt);
        }
    }

    fn lower_stmt(&mut self, stmt: &'a HirStmt) {
        let stmt_label = self.pending_label.take();
        match stmt {
            HirStmt::VarDecl { .. } | HirStmt::Assign { .. } | HirStmt::Expr { .. } => {
                self.emit(FlatOp::ExecStmt(stmt));
            }
            HirStmt::Return { value, span } => {
                self.emit(FlatOp::Return {
                    value: value.as_ref(),
                    span: *span,
                });
            }
            HirStmt::Throw { span, .. } => {
                self.emit(FlatOp::Throw { span: *span });
            }
            HirStmt::Defer { body, span } => {
                self.emit(FlatOp::PushDefer {
                    body: body.as_slice(),
                    span: *span,
                });
            }
            HirStmt::Spawn { span, .. } => {
                // Concurrent spawn remains strictly fail-closed in the concrete kernel.
                self.emit(FlatOp::Halt { span: Some(*span) });
            }
            HirStmt::Label { name, stmt, .. } => {
                let target_pc = self.ops.len();
                self.labels.insert(name.as_str(), target_pc);
                if let Some(inner) = stmt {
                    self.pending_label = Some(name.as_str());
                    self.lower_stmt(inner);
                    self.pending_label = None;
                }
            }
            HirStmt::Goto { label, span } => {
                self.emit(FlatOp::JumpLabel {
                    label: label.as_str(),
                    span: *span,
                });
            }
            HirStmt::Break { label, span } => {
                let group = match label.as_deref() {
                    Some(lbl) => self
                        .break_stack
                        .iter_mut()
                        .rev()
                        .find(|g| g.label == Some(lbl)),
                    None => self.break_stack.last_mut(),
                };
                if let Some(g) = group {
                    let op_idx = self.ops.len();
                    self.ops.push(FlatOp::Jump {
                        target: usize::MAX,
                        span: Some(*span),
                    });
                    g.fixups.push(op_idx);
                } else {
                    self.emit(FlatOp::Halt { span: Some(*span) });
                }
            }
            HirStmt::Continue { label, span } => {
                let group = match label.as_deref() {
                    Some(lbl) => self
                        .continue_stack
                        .iter_mut()
                        .rev()
                        .find(|g| g.label == Some(lbl)),
                    None => self.continue_stack.last_mut(),
                };
                if let Some(g) = group {
                    let op_idx = self.ops.len();
                    self.ops.push(FlatOp::Jump {
                        target: usize::MAX,
                        span: Some(*span),
                    });
                    g.fixups.push(op_idx);
                } else {
                    self.emit(FlatOp::Halt { span: Some(*span) });
                }
            }
            HirStmt::Block { stmts, span } => {
                if !stmts.is_empty() {
                    let guard_idx = self.emit(FlatOp::PpGuard {
                        span: *span,
                        skip_pc: usize::MAX,
                    });
                    self.lower_stmts(stmts);
                    let end_pc = self.ops.len();
                    self.patch_jump(guard_idx, end_pc);
                }
            }
            HirStmt::ScopedResource {
                resources,
                body,
                span,
                ..
            } => {
                if !resources.is_empty() || !body.is_empty() {
                    let guard_idx = self.emit(FlatOp::PpGuard {
                        span: *span,
                        skip_pc: usize::MAX,
                    });
                    self.lower_stmts(resources);
                    self.lower_stmts(body);
                    let end_pc = self.ops.len();
                    self.patch_jump(guard_idx, end_pc);
                }
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                span,
            } => {
                let branch_idx = self.emit(FlatOp::BranchIfFalse {
                    cond,
                    false_pc: usize::MAX,
                    skip_pc: usize::MAX,
                    span: *span,
                });
                self.lower_stmts(then_body);
                if else_body.is_empty() {
                    let end_pc = self.ops.len();
                    if let FlatOp::BranchIfFalse {
                        false_pc, skip_pc, ..
                    } = &mut self.ops[branch_idx]
                    {
                        *false_pc = end_pc;
                        *skip_pc = end_pc;
                    }
                } else {
                    let jump_end_idx = self.emit(FlatOp::Jump {
                        target: usize::MAX,
                        span: None,
                    });
                    let else_pc = self.ops.len();
                    self.lower_stmts(else_body);
                    let end_pc = self.ops.len();
                    if let FlatOp::BranchIfFalse {
                        false_pc, skip_pc, ..
                    } = &mut self.ops[branch_idx]
                    {
                        *false_pc = else_pc;
                        *skip_pc = end_pc;
                    }
                    self.patch_jump(jump_end_idx, end_pc);
                }
            }
            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                span,
            } => {
                let dispatch_idx = self.emit(FlatOp::SwitchDispatch {
                    scrutinee,
                    arms: Vec::with_capacity(arms.len()),
                    default_pc: usize::MAX,
                    end_pc: usize::MAX,
                    span: *span,
                });
                self.break_stack.push(JumpTargetGroup {
                    label: stmt_label,
                    fixups: Vec::new(),
                });

                let mut arm_targets = Vec::with_capacity(arms.len());
                let mut end_jumps = Vec::new();
                for (i, arm) in arms.iter().enumerate() {
                    let arm_pc = self.ops.len();
                    arm_targets.push(SwitchArmTarget {
                        patterns: arm.patterns.as_slice(),
                        target_pc: arm_pc,
                    });
                    self.lower_stmts(&arm.body);
                    let is_last = i + 1 == arms.len();
                    if !arm.falls_through || is_last {
                        // Non-fallthrough languages jump out after every arm;
                        // fallthrough languages fall from arms[i] into arms[i+1],
                        // and jump past `default` after the last arm.
                        if !is_last || !default.is_empty() {
                            let j = self.emit(FlatOp::Jump {
                                target: usize::MAX,
                                span: None,
                            });
                            end_jumps.push(j);
                        }
                    }
                }

                let default_pc = if default.is_empty() {
                    self.ops.len()
                } else {
                    let dpc = self.ops.len();
                    self.lower_stmts(default);
                    dpc
                };
                let switch_end_pc = self.ops.len();

                if let Some(break_group) = self.break_stack.pop() {
                    self.patch_group(break_group, switch_end_pc);
                }
                for j in end_jumps {
                    self.patch_jump(j, switch_end_pc);
                }
                if let FlatOp::SwitchDispatch {
                    arms: dst_arms,
                    default_pc: dst_default,
                    end_pc: dst_end,
                    ..
                } = &mut self.ops[dispatch_idx]
                {
                    *dst_arms = arm_targets;
                    *dst_default = if default.is_empty() {
                        switch_end_pc
                    } else {
                        default_pc
                    };
                    *dst_end = switch_end_pc;
                }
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
            } => {
                let loop_id = self.next_loop_id;
                self.next_loop_id += 1;

                let guard_idx = if init.is_some() {
                    Some(self.emit(FlatOp::PpGuard {
                        span: *span,
                        skip_pc: usize::MAX,
                    }))
                } else {
                    None
                };
                if let Some(init_stmt) = init {
                    self.lower_stmt(init_stmt);
                }

                let pp_span = if init.is_some() { None } else { Some(*span) };

                // Flavor 1: `for-in` loop
                let for_in_var = match iter_var {
                    Some(HirTarget::Ident(iv)) => Some(Some(iv.as_str())),
                    Some(HirTarget::Wildcard) => Some(None),
                    _ => None,
                };
                if let (Some(var_name), Some(ie)) = (for_in_var, iter_expr.as_ref()) {
                    let init_idx = self.emit(FlatOp::ForInInit {
                        loop_id,
                        iter_expr: ie,
                        start_pc: usize::MAX,
                        end_pc: usize::MAX,
                        span: *span,
                        pp_span,
                    });
                    let header_pc = self.ops.len();
                    let next_idx = self.emit(FlatOp::ForInNext {
                        loop_id,
                        var_name,
                        end_pc: usize::MAX,
                    });

                    self.break_stack.push(JumpTargetGroup {
                        label: stmt_label,
                        fixups: Vec::new(),
                    });
                    self.continue_stack.push(JumpTargetGroup {
                        label: stmt_label,
                        fixups: Vec::new(),
                    });

                    self.lower_stmts(body);
                    self.emit(FlatOp::Jump {
                        target: header_pc,
                        span: None,
                    });
                    let loop_end_pc = self.ops.len();

                    if let Some(cont_group) = self.continue_stack.pop() {
                        self.patch_group(cont_group, header_pc);
                    }
                    if let Some(break_group) = self.break_stack.pop() {
                        self.patch_group(break_group, loop_end_pc);
                    }
                    if let Some(g) = guard_idx {
                        self.patch_jump(g, loop_end_pc);
                    }
                    if let FlatOp::ForInInit {
                        start_pc, end_pc, ..
                    } = &mut self.ops[init_idx]
                    {
                        *start_pc = header_pc;
                        *end_pc = loop_end_pc;
                    }
                    if let FlatOp::ForInNext { end_pc, .. } = &mut self.ops[next_idx] {
                        *end_pc = loop_end_pc;
                    }
                    return;
                }

                // Flavor 2a: `do { body } while (cond);`
                if *is_do_while {
                    let enter_idx = self.emit(FlatOp::LoopEnter {
                        loop_id,
                        start_pc: usize::MAX,
                        end_pc: usize::MAX,
                        pp_span,
                    });
                    let body_pc = self.ops.len();

                    self.break_stack.push(JumpTargetGroup {
                        label: stmt_label,
                        fixups: Vec::new(),
                    });
                    self.continue_stack.push(JumpTargetGroup {
                        label: stmt_label,
                        fixups: Vec::new(),
                    });

                    self.lower_stmts(body);
                    let update_pc = self.ops.len();
                    if let Some(upd) = update {
                        self.lower_stmt(upd);
                    }
                    let check_idx = self.emit(FlatOp::DoWhileCheck {
                        loop_id,
                        cond: cond.as_ref(),
                        body_pc,
                        end_pc: usize::MAX,
                    });
                    let loop_end_pc = self.ops.len();

                    if let Some(cont_group) = self.continue_stack.pop() {
                        self.patch_group(cont_group, update_pc);
                    }
                    if let Some(break_group) = self.break_stack.pop() {
                        self.patch_group(break_group, loop_end_pc);
                    }
                    if let Some(g) = guard_idx {
                        self.patch_jump(g, loop_end_pc);
                    }
                    if let FlatOp::LoopEnter {
                        start_pc, end_pc, ..
                    } = &mut self.ops[enter_idx]
                    {
                        *start_pc = body_pc;
                        *end_pc = loop_end_pc;
                    }
                    if let FlatOp::DoWhileCheck { end_pc, .. } = &mut self.ops[check_idx] {
                        *end_pc = loop_end_pc;
                    }
                    return;
                }

                // Flavor 2b: `while (cond)` / `for (init; cond; update)`
                let enter_idx = self.emit(FlatOp::LoopEnter {
                    loop_id,
                    start_pc: usize::MAX,
                    end_pc: usize::MAX,
                    pp_span,
                });
                let cond_pc = self.ops.len();
                let check_idx = self.emit(FlatOp::LoopCheck {
                    loop_id,
                    cond: cond.as_ref(),
                    start_pc: cond_pc,
                    end_pc: usize::MAX,
                });

                self.break_stack.push(JumpTargetGroup {
                    label: stmt_label,
                    fixups: Vec::new(),
                });
                self.continue_stack.push(JumpTargetGroup {
                    label: stmt_label,
                    fixups: Vec::new(),
                });

                self.lower_stmts(body);
                let update_pc = self.ops.len();
                if let Some(upd) = update {
                    self.lower_stmt(upd);
                }
                self.emit(FlatOp::Jump {
                    target: cond_pc,
                    span: None,
                });
                let loop_end_pc = self.ops.len();

                if let Some(cont_group) = self.continue_stack.pop() {
                    self.patch_group(cont_group, update_pc);
                }
                if let Some(break_group) = self.break_stack.pop() {
                    self.patch_group(break_group, loop_end_pc);
                }
                if let Some(g) = guard_idx {
                    self.patch_jump(g, loop_end_pc);
                }
                if let FlatOp::LoopEnter {
                    start_pc, end_pc, ..
                } = &mut self.ops[enter_idx]
                {
                    *start_pc = cond_pc;
                    *end_pc = loop_end_pc;
                }
                if let FlatOp::LoopCheck { end_pc, .. } = &mut self.ops[check_idx] {
                    *end_pc = loop_end_pc;
                }
            }
            HirStmt::Try {
                resources,
                body,
                catches,
                finally,
                span,
            } => {
                let try_id = self.next_try_id;
                self.next_try_id += 1;

                let guard_idx = if !resources.is_empty() {
                    Some(self.emit(FlatOp::PpGuard {
                        span: *span,
                        skip_pc: usize::MAX,
                    }))
                } else {
                    None
                };
                self.lower_stmts(resources);

                let pp_span = if resources.is_empty() {
                    Some(*span)
                } else {
                    None
                };
                let enter_idx = self.emit(FlatOp::TryEnter {
                    try_id,
                    region_start_pc: usize::MAX,
                    catch_pc: None,
                    finally_pc: None,
                    after_pc: usize::MAX,
                    pp_span,
                });
                let region_start_pc = self.ops.len();
                self.lower_stmts(body);
                let body_end_idx = self.emit(FlatOp::TryBodyEnd {
                    try_id,
                    after_pc: usize::MAX,
                });

                let mut catch_end_idx = None;
                let catch_pc = if let Some(handler) = catches.first() {
                    let cpc = self.ops.len();
                    self.lower_stmts(&handler.body);
                    catch_end_idx = Some(self.emit(FlatOp::TryCatchEnd {
                        try_id,
                        after_pc: usize::MAX,
                    }));
                    Some(cpc)
                } else {
                    None
                };

                let finally_pc = if !finally.is_empty() {
                    let fpc = self.ops.len();
                    self.lower_stmts(finally);
                    self.emit(FlatOp::TryFinallyEnd { try_id });
                    Some(fpc)
                } else {
                    None
                };

                let after_pc = self.ops.len();
                if let Some(g) = guard_idx {
                    self.patch_jump(g, after_pc);
                }
                if let FlatOp::TryEnter {
                    region_start_pc: dst_start,
                    catch_pc: dst_catch,
                    finally_pc: dst_fin,
                    after_pc: dst_after,
                    ..
                } = &mut self.ops[enter_idx]
                {
                    *dst_start = region_start_pc;
                    *dst_catch = catch_pc;
                    *dst_fin = finally_pc;
                    *dst_after = after_pc;
                }
                if let FlatOp::TryBodyEnd {
                    after_pc: dst_after,
                    ..
                } = &mut self.ops[body_end_idx]
                {
                    *dst_after = after_pc;
                }
                if let Some(ce_idx) = catch_end_idx
                    && let FlatOp::TryCatchEnd {
                        after_pc: dst_after,
                        ..
                    } = &mut self.ops[ce_idx]
                {
                    *dst_after = after_pc;
                }
            }
            HirStmt::LocalFn(_) => {}
        }
    }
}
