//! Pure demand-driven backward symbolic string evaluator directly over Maple's Micro-IR
//! (`blocks`, `insts`, `const_strs`, `call_sites`, `param_vars`).
//!
//! Reconstructs compile-time constant string skeletons and per-hole dynamic variable provenances
//! (`TemplateHole`) strictly on demand at sink sites — with zero eager workspace passes, zero
//! shadow AST expression maps, and zero hardcoded language or method names.

use std::collections::{HashSet, VecDeque};

use maple_abi::{
    MAPLE_NO_BLOCK, MERGE_STR_CONCAT, MapleInst, OP_CALL_SUMMARY, OP_CHARSET_GUARD,
    OP_CHARSET_INTERSECT, OP_CONST_BINOP, OP_COPY, OP_GUARD_SANITIZE, OP_KILL, OP_LOAD_KEY,
    OP_MERGE, OP_RETURN, OP_SANITIZE, OP_SINK, OP_SOURCE, OP_STORE_KEY, param_tag_bit,
};

use crate::lower::{LoweredFile, LoweredFunction, PendingCallSite};

/// Maximum distinct dynamic holes retained in a single [`SymbolicTemplate`].
pub const MAX_TEMPLATE_HOLES: usize = 8;
/// Maximum total compile-time constant bytes retained in a single [`SymbolicTemplate`].
pub const MAX_TEMPLATE_CONST_BYTES: usize = 1024;
/// Maximum raw symbolic parts retained during backward evaluation.
pub const MAX_TEMPLATE_PARTS: usize = 32;

const MAX_DEPTH: usize = 10;
const MAX_STEPS: usize = 128;
const MAX_BOUNDARY_CALL_DEPTH: usize = 5;
const MAX_BOUNDARY_TARGETS_PER_CALL: usize = 2;
const MAX_BOUNDARY_RESULTS: usize = 8;
const MAX_BOUNDARY_VISITS: usize = 32;

/// One sink/escaping-call site discovered inside a resolved callee chain while evaluating
/// a caller's tainted call site (`caller_gid`, `cs`) with `caller_gid`'s frame pre-pushed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CalleeBoundaryEval {
    /// Global function ID of the callee containing the boundary sink/call.
    pub callee_gid: u32,
    /// Instruction index inside `callee_gid` of the sink/call.
    pub callee_inst_idx: u32,
    /// Known catalog rule ID if `Some(1 | 2 | 3 | 10)` (from `OP_SINK` inside `callee`),
    /// or `None` for an unresolved escaping external call inside `callee`.
    pub known_rule_id: Option<u32>,
    /// Raw callee name of the boundary call (e.g. `"proprietary_driver"` or `"cursor.execute"`).
    pub boundary_callee: String,
    /// Source span `(start_byte, end_byte)` of the boundary sink/call inside `callee_gid`.
    pub callee_span: (u32, u32),
    /// Fully composed symbolic template where every `TemplateHole` has `gid == caller_gid`!
    pub template: SymbolicTemplate,
}

/// Provenance of one dynamic hole inside a [`SymbolicTemplate`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TemplateHole {
    pub hole_id: u8,
    /// Always `root_gid` so callers can read `SolverScratch::block_out_slot` in O(1).
    pub gid: u32,
    pub var_id: u16,
    pub block_idx: u16,
}

/// Reconstructed symbolic string expression at a sink: compile-time constant chunks interleaved
/// with `__MAPLE_H0__`..`__MAPLE_H7__` hole markers and exact per-hole variable provenances.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymbolicTemplate {
    pub template: String,
    pub const_skeleton: String,
    pub holes: Vec<TemplateHole>,
}

/// Lightweight O(1) read-only index mapping `global_func_id -> (file_idx, fn_idx)`.
pub struct WorkspaceFuncs<'a> {
    files: &'a [LoweredFile],
    by_gid: Vec<Option<(usize, usize)>>,
}

impl<'a> WorkspaceFuncs<'a> {
    /// Builds an O(1) lookup table across `files` in O(F) time with zero function cloning.
    pub fn new(files: &'a [LoweredFile]) -> Self {
        let mut max_gid: Option<usize> = None;
        for file in files {
            for func in &file.functions {
                let g = func.func_id as usize;
                max_gid = Some(max_gid.map_or(g, |m| m.max(g)));
            }
        }
        let mut by_gid = match max_gid {
            Some(m) => vec![None; m + 1],
            None => Vec::new(),
        };
        for (fi, file) in files.iter().enumerate() {
            for (fni, func) in file.functions.iter().enumerate() {
                if let Some(slot) = by_gid.get_mut(func.func_id as usize) {
                    *slot = Some((fi, fni));
                }
            }
        }
        Self { files, by_gid }
    }

    /// Returns the lowered function for global function ID `gid`, if present.
    pub fn get(&self, gid: u32) -> Option<&'a LoweredFunction> {
        let (fi, fni) = (*self.by_gid.get(gid as usize)?)?;
        self.files.get(fi)?.functions.get(fni)
    }
}

#[derive(Clone, Debug)]
enum EvalPart {
    Const(String),
    Hole {
        gid: u32,
        var_id: u16,
        block_idx: u16,
    },
}

#[derive(Clone, Copy)]
struct EvalFrame<'a> {
    gid: u32,
    call_inst_idx: u32,
    call_block_idx: u16,
    arg_vars: &'a [u16],
    receiver_var: Option<u16>,
}

struct EvalCtx<'a> {
    ws: &'a WorkspaceFuncs<'a>,
    root_gid: u32,
    frames: Vec<EvalFrame<'a>>,
    /// `(call_ret_var, call_block_idx)` of the first call stepped into from `root_gid`.
    root_fallback: Option<(u16, u16)>,
    active_defs: HashSet<(u32, u32)>,
    steps: usize,
}

struct ReachingDefs {
    defs: Vec<(u32, u16)>,
    hit_cycle: bool,
    reached_entry_undef: bool,
}

/// Demand-driven backward evaluation of `var_id` at instruction `at_inst` in `root_gid`.
///
/// Walks ONLY the existing Maple IR (`blocks`, `insts`, `const_strs`, `call_sites`, `param_vars`).
/// Returns `Some(SymbolicTemplate)` iff `var_id` evaluates to an erasure shape
/// (at least one non-whitespace compile-time `Const` chunk AND at least one dynamic `Hole`).
pub fn eval_symbolic_string(
    ws: &WorkspaceFuncs<'_>,
    root_gid: u32,
    var_id: u16,
    at_inst: u32,
) -> Option<SymbolicTemplate> {
    let root_func = ws.get(root_gid)?;
    let start_block = block_of_inst(root_func, at_inst).or_else(|| {
        if root_func.blocks.is_empty() {
            None
        } else {
            Some((root_func.blocks.len() - 1) as u16)
        }
    })?;

    let mut ctx = EvalCtx {
        ws,
        root_gid,
        frames: Vec::new(),
        root_fallback: None,
        active_defs: HashSet::new(),
        steps: 0,
    };

    let parts = ctx.eval_var(root_gid, var_id, at_inst, start_block, 0)?;
    materialize(parts)
}

/// Evaluates resolved callee chains reachable from `(caller_gid, cs)` (up to call depth 3)
/// with `caller_gid`'s `EvalFrame` pre-pushed on `EvalCtx`.
///
/// Unifies:
/// 1. Wrapped unknown external sinks (`routes.py -> db.run(q) -> proprietary_driver(q)`)
/// 2. Split-boundary shapes (`routes.py: w = f"WHERE id = {u}"; repo.query(w)` -> `repo.py: exec("SELECT * FROM users " + w)`)
/// 3. Cross-file OOP runners (`b.where_org(org); b.execute()` -> `builder.py: exec(f"SELECT ... {self.clause}")`)
///
/// Every returned `TemplateHole` is guaranteed to have `gid == caller_gid` so callers can read
/// exact per-hole `MapleSlot` from `caller_gid`'s `SolverScratch` in O(1).
pub fn eval_call_boundary_sinks(
    ws: &WorkspaceFuncs<'_>,
    caller_gid: u32,
    cs: &PendingCallSite,
) -> Vec<CalleeBoundaryEval> {
    if cs.resolved_targets.is_empty() {
        return Vec::new();
    }
    let mut ctx = EvalCtx {
        ws,
        root_gid: caller_gid,
        frames: Vec::new(),
        root_fallback: None,
        active_defs: HashSet::new(),
        steps: 0,
    };
    let mut visited_gids: HashSet<u32> = HashSet::new();
    visited_gids.insert(caller_gid);
    let mut results: Vec<CalleeBoundaryEval> = Vec::new();
    let mut visits: usize = 0;

    ctx.descend_call_boundary(
        caller_gid,
        cs,
        1,
        &mut visited_gids,
        &mut visits,
        &mut results,
    );
    results
}

impl<'a> EvalCtx<'a> {
    fn descend_call_boundary(
        &mut self,
        cur_caller_gid: u32,
        cs: &'a PendingCallSite,
        call_depth: usize,
        visited_gids: &mut HashSet<u32>,
        visits: &mut usize,
        results: &mut Vec<CalleeBoundaryEval>,
    ) {
        if results.len() >= MAX_BOUNDARY_RESULTS || *visits >= MAX_BOUNDARY_VISITS {
            return;
        }
        let frame = EvalFrame {
            gid: cur_caller_gid,
            call_inst_idx: cs.inst_idx,
            call_block_idx: cs.block_idx,
            arg_vars: &cs.arg_vars,
            receiver_var: cs.receiver_var,
        };
        self.frames.push(frame);

        let mut tried_targets = 0usize;
        for &tgid in &cs.resolved_targets {
            if tried_targets >= MAX_BOUNDARY_TARGETS_PER_CALL
                || results.len() >= MAX_BOUNDARY_RESULTS
                || *visits >= MAX_BOUNDARY_VISITS
            {
                break;
            }
            if visited_gids.contains(&tgid) {
                continue;
            }
            let Some(callee) = self.ws.get(tgid) else {
                continue;
            };
            if !callee.has_body {
                continue;
            }
            tried_targets += 1;
            *visits += 1;
            visited_gids.insert(tgid);

            let mut covered_call_sites: HashSet<u32> = HashSet::new();

            // 1. Known `OP_SINK` instructions (rules 1, 2, 3, 10) inside `callee`.
            for (idx, inst) in callee.insts.iter().enumerate() {
                if results.len() >= MAX_BOUNDARY_RESULTS {
                    break;
                }
                if inst.op != OP_SINK || !matches!(inst.dst, 1 | 2 | 3 | 10) {
                    continue;
                }
                let sink_inst_idx = idx as u32;
                let Some(sink_blk) = block_of_inst(callee, sink_inst_idx) else {
                    continue;
                };
                self.steps = 0;
                self.active_defs.clear();
                if let Some(parts) = self.eval_var(tgid, inst.src1, sink_inst_idx, sink_blk, 0)
                    && let Some(sym) = materialize(parts)
                    && sym.holes.iter().all(|h| h.gid == self.root_gid)
                {
                    let spec_owner = callee
                        .call_sites
                        .iter()
                        .find(|inner| inner.speculative_sink_insts.contains(&sink_inst_idx));
                    let boundary_callee = if let Some(inner) = spec_owner {
                        covered_call_sites.insert(inner.inst_idx);
                        inner.callee_raw.clone()
                    } else {
                        callee.qualified_name.clone()
                    };
                    let callee_span = callee
                        .inst_spans
                        .get(idx)
                        .copied()
                        .unwrap_or((callee.start_byte, callee.end_byte));
                    results.push(CalleeBoundaryEval {
                        callee_gid: tgid,
                        callee_inst_idx: sink_inst_idx,
                        known_rule_id: Some(inst.dst as u32),
                        boundary_callee,
                        callee_span,
                        template: sym,
                    });
                }
            }

            // 2. Unresolved escaping external calls inside `callee`.
            for inner_cs in &callee.call_sites {
                if results.len() >= MAX_BOUNDARY_RESULTS {
                    break;
                }
                if !inner_cs.resolved_targets.is_empty()
                    || covered_call_sites.contains(&inner_cs.inst_idx)
                {
                    continue;
                }
                for &av in &inner_cs.arg_vars {
                    self.steps = 0;
                    self.active_defs.clear();
                    if let Some(parts) =
                        self.eval_var(tgid, av, inner_cs.inst_idx, inner_cs.block_idx, 0)
                        && let Some(sym) = materialize(parts)
                        && sym.holes.iter().all(|h| h.gid == self.root_gid)
                    {
                        results.push(CalleeBoundaryEval {
                            callee_gid: tgid,
                            callee_inst_idx: inner_cs.inst_idx,
                            known_rule_id: None,
                            boundary_callee: inner_cs.callee_raw.clone(),
                            callee_span: (inner_cs.start_byte, inner_cs.end_byte),
                            template: sym,
                        });
                        break;
                    }
                }
            }

            // 3. Recurse into resolved internal calls inside `callee` up to depth 3.
            if call_depth < MAX_BOUNDARY_CALL_DEPTH {
                for inner_cs in &callee.call_sites {
                    if results.len() >= MAX_BOUNDARY_RESULTS || *visits >= MAX_BOUNDARY_VISITS {
                        break;
                    }
                    if inner_cs.resolved_targets.is_empty() {
                        continue;
                    }
                    self.descend_call_boundary(
                        tgid,
                        inner_cs,
                        call_depth + 1,
                        visited_gids,
                        visits,
                        results,
                    );
                }
            }

            visited_gids.remove(&tgid);
        }

        self.frames.pop();
    }

    fn make_hole(&self, cur_gid: u32, cur_var: u16, use_block: u16) -> EvalPart {
        if cur_gid == self.root_gid {
            EvalPart::Hole {
                gid: self.root_gid,
                var_id: cur_var,
                block_idx: use_block,
            }
        } else if let Some((fb_var, fb_blk)) = self.root_fallback {
            EvalPart::Hole {
                gid: self.root_gid,
                var_id: fb_var,
                block_idx: fb_blk,
            }
        } else {
            EvalPart::Hole {
                gid: cur_gid,
                var_id: cur_var,
                block_idx: use_block,
            }
        }
    }

    fn eval_var(
        &mut self,
        cur_gid: u32,
        cur_var: u16,
        before_inst: u32,
        use_block: u16,
        depth: usize,
    ) -> Option<Vec<EvalPart>> {
        if depth >= MAX_DEPTH || self.steps >= MAX_STEPS {
            return Some(vec![self.make_hole(cur_gid, cur_var, use_block)]);
        }
        self.steps += 1;

        let cur_func = self.ws.get(cur_gid)?;
        let reaching = find_reaching_defs(
            cur_func,
            cur_gid,
            cur_var,
            before_inst,
            use_block,
            &self.active_defs,
        );

        if reaching.defs.is_empty() {
            if reaching.hit_cycle && !reaching.reached_entry_undef {
                // Cyclic self-reference with no non-cyclic prefix (loop back-edge).
                return Some(Vec::new());
            }
            // No reaching def in this function: if formal param and we have a caller frame, step up!
            if let Some(parts) = self.try_eval_caller_param(cur_func, cur_var, depth) {
                return Some(parts);
            }
            return Some(vec![self.make_hole(cur_gid, cur_var, use_block)]);
        }

        let multi_def = reaching.defs.len() > 1 || reaching.reached_entry_undef;
        let mut best: Option<Vec<EvalPart>> = None;
        for (def_inst_idx, def_block) in reaching.defs {
            let cand = self.eval_def(
                cur_func,
                cur_gid,
                cur_var,
                def_inst_idx,
                def_block,
                use_block,
                depth,
            )?;
            best = Some(match best {
                None => cand,
                Some(prev) => pick_best_parts(prev, cand),
            });
        }

        // If one CFG path reached entry without defining `cur_var` (e.g. `if cond: x = "safe"`),
        // also consider the caller argument from the unmodified path.
        if reaching.reached_entry_undef
            && let Some(param_parts) = self.try_eval_caller_param(cur_func, cur_var, depth)
        {
            best = Some(match best {
                None => param_parts,
                Some(prev) => pick_best_parts(prev, param_parts),
            });
        }

        // Phi-Node Multi-Branch Soundness: when `cur_var` has multiple reaching definitions across
        // distinct CFG branches (e.g. `try { data = int(u) } catch { data = u }`) and none of the
        // reaching definitions constructed a compile-time string template (`Const` chunks), never
        // drop the other branch by picking a single branch's sub-variable — keep `cur_var` at
        // `use_block` so the prover reads the sound CFG lattice join from `SolverScratch`!
        if multi_def
            && best
                .as_ref()
                .is_some_and(|parts| !parts.iter().any(|p| matches!(p, EvalPart::Const(_))))
        {
            return Some(vec![self.make_hole(cur_gid, cur_var, use_block)]);
        }

        best
    }

    fn try_eval_caller_param(
        &mut self,
        cur_func: &LoweredFunction,
        cur_var: u16,
        depth: usize,
    ) -> Option<Vec<EvalPart>> {
        let p_idx = cur_func.param_vars.iter().position(|&p| p == cur_var)?;
        let frame = self.frames.pop()?;
        let res = if let Some(&arg_v) = frame.arg_vars.get(p_idx) {
            self.eval_var(
                frame.gid,
                arg_v,
                frame.call_inst_idx,
                frame.call_block_idx,
                depth + 1,
            )
        } else {
            None
        };
        self.frames.push(frame);
        res
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_def(
        &mut self,
        cur_func: &'a LoweredFunction,
        cur_gid: u32,
        cur_var: u16,
        def_inst_idx: u32,
        def_block: u16,
        use_block: u16,
        depth: usize,
    ) -> Option<Vec<EvalPart>> {
        let inst = *cur_func.insts.get(def_inst_idx as usize)?;
        let hole_block = if cur_gid == self.root_gid {
            use_block
        } else {
            def_block
        };

        if !self.active_defs.insert((cur_gid, def_inst_idx)) {
            return Some(Vec::new());
        }

        let res = match inst.op {
            OP_KILL => {
                if let Ok(pos) = cur_func
                    .const_strs
                    .binary_search_by_key(&def_inst_idx, |(idx, _)| *idx)
                {
                    Some(vec![EvalPart::Const(cur_func.const_strs[pos].1.clone())])
                } else {
                    Some(vec![self.make_hole(cur_gid, cur_var, hole_block)])
                }
            }
            OP_COPY => self.eval_var(cur_gid, inst.src1, def_inst_idx, def_block, depth + 1),
            OP_SANITIZE | OP_CHARSET_INTERSECT | OP_CHARSET_GUARD | OP_GUARD_SANITIZE
            | OP_CONST_BINOP => {
                // Keep `cur_var` (post-sanitized / post-guarded / non-string slot), never `src1`.
                Some(vec![self.make_hole(cur_gid, cur_var, hole_block)])
            }
            OP_MERGE => {
                if inst.aux == MERGE_STR_CONCAT {
                    let mut lhs =
                        self.eval_var(cur_gid, inst.src1, def_inst_idx, def_block, depth + 1)?;
                    let rhs =
                        self.eval_var(cur_gid, inst.src2, def_inst_idx, def_block, depth + 1)?;
                    let remaining = MAX_TEMPLATE_PARTS.saturating_sub(lhs.len());
                    lhs.extend(rhs.into_iter().take(remaining));
                    Some(lhs)
                } else {
                    Some(vec![self.make_hole(cur_gid, cur_var, hole_block)])
                }
            }
            OP_LOAD_KEY => {
                if inst.aux == 1 {
                    self.eval_load_key(
                        cur_func,
                        cur_gid,
                        cur_var,
                        inst.src1,
                        inst.imm,
                        def_inst_idx,
                        def_block,
                        hole_block,
                        depth,
                    )
                } else {
                    Some(vec![self.make_hole(cur_gid, cur_var, hole_block)])
                }
            }
            OP_CALL_SUMMARY => {
                self.eval_call_summary(cur_func, cur_gid, cur_var, def_inst_idx, hole_block, depth)
            }
            OP_SOURCE => {
                // Class-field reads emit `OP_LOAD_KEY { dst }` immediately followed by `OP_SOURCE { dst }`
                // to seed class-field taint; inspect the underlying `OP_LOAD_KEY` first.
                if def_inst_idx > 0
                    && cur_func
                        .blocks
                        .get(def_block as usize)
                        .is_some_and(|b| def_inst_idx > b.inst_start)
                    && let Some(prev) = cur_func.insts.get((def_inst_idx - 1) as usize)
                    && prev.op == OP_LOAD_KEY
                    && prev.aux == 1
                    && prev.dst == cur_var
                {
                    self.eval_load_key(
                        cur_func,
                        cur_gid,
                        cur_var,
                        prev.src1,
                        prev.imm,
                        def_inst_idx - 1,
                        def_block,
                        hole_block,
                        depth,
                    )
                } else {
                    let is_param_seed = cur_func
                        .param_vars
                        .iter()
                        .position(|&p| p == cur_var)
                        .is_some_and(|p_idx| {
                            let bit = param_tag_bit(p_idx as u8);
                            bit != 0 && (inst.imm & bit) != 0
                        });
                    if is_param_seed
                        && let Some(parts) = self.try_eval_caller_param(cur_func, cur_var, depth)
                    {
                        Some(parts)
                    } else {
                        Some(vec![self.make_hole(cur_gid, cur_var, hole_block)])
                    }
                }
            }
            _ => Some(vec![self.make_hole(cur_gid, cur_var, hole_block)]),
        };

        self.active_defs.remove(&(cur_gid, def_inst_idx));
        res
    }

    fn eval_call_summary(
        &mut self,
        cur_func: &'a LoweredFunction,
        cur_gid: u32,
        cur_var: u16,
        def_inst_idx: u32,
        hole_block: u16,
        depth: usize,
    ) -> Option<Vec<EvalPart>> {
        let Some(cs) = cur_func
            .call_sites
            .iter()
            .find(|c| c.inst_idx == def_inst_idx)
        else {
            return Some(vec![self.make_hole(cur_gid, cur_var, hole_block)]);
        };

        let frame = EvalFrame {
            gid: cur_gid,
            call_inst_idx: cs.inst_idx,
            call_block_idx: cs.block_idx,
            arg_vars: &cs.arg_vars,
            receiver_var: cs.receiver_var,
        };

        let prev_fallback = self.root_fallback;
        if cur_gid == self.root_gid && self.root_fallback.is_none() {
            self.root_fallback = Some((cs.ret_var, cs.block_idx));
        }
        self.frames.push(frame);

        let mut best: Option<Vec<EvalPart>> = None;
        let mut tried_targets = 0usize;
        for &tgid in &cs.resolved_targets {
            if tried_targets >= 2 {
                break;
            }
            let Some(callee) = self.ws.get(tgid) else {
                continue;
            };
            if !callee.has_body {
                continue;
            }
            tried_targets += 1;

            let mut ret_count = 0usize;
            for (i, rinst) in callee.insts.iter().enumerate() {
                if rinst.op != OP_RETURN {
                    continue;
                }
                let Some(rblk) = block_of_inst(callee, i as u32) else {
                    continue;
                };
                ret_count += 1;
                if let Some(cand) = self.eval_var(tgid, rinst.src1, i as u32, rblk, depth + 1) {
                    best = Some(match best {
                        None => cand,
                        Some(prev) => pick_best_parts(prev, cand),
                    });
                }
                if ret_count >= 4 {
                    break;
                }
            }
        }

        self.frames.pop();
        self.root_fallback = prev_fallback;

        match best {
            Some(parts) if has_non_empty_const(&parts) => Some(parts),
            Some(parts) if !parts.is_empty() && all_holes_in_root(&parts, self.root_gid) => {
                Some(parts)
            }
            _ => Some(vec![self.make_hole(cur_gid, cur_var, hole_block)]),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_load_key(
        &mut self,
        cur_func: &'a LoweredFunction,
        cur_gid: u32,
        cur_var: u16,
        base_var: u16,
        key_hash: u64,
        def_inst_idx: u32,
        def_block: u16,
        hole_block: u16,
        depth: usize,
    ) -> Option<Vec<EvalPart>> {
        // 1. Local store or setter call on `base_var` (or a copy alias) in `cur_func`.
        if let Some(parts) = self.find_and_eval_key_writer(
            cur_func,
            cur_gid,
            base_var,
            key_hash,
            def_inst_idx,
            def_block,
            depth,
        ) {
            return Some(parts);
        }

        // 2. Step up through caller frames (receiver or parameter object) and search for direct
        //    `OP_STORE_KEY` or an earlier setter call on the same receiver object, supporting
        //    arbitrary nesting (`caller -> helper(b) -> b.execute()`).
        if let Some(parts) = self.eval_load_key_from_frames(cur_func, base_var, key_hash, depth) {
            return Some(parts);
        }

        Some(vec![self.make_hole(cur_gid, cur_var, hole_block)])
    }

    fn eval_load_key_from_frames(
        &mut self,
        cur_func: &'a LoweredFunction,
        base_var: u16,
        key_hash: u64,
        depth: usize,
    ) -> Option<Vec<EvalPart>> {
        if depth >= MAX_DEPTH || self.steps >= MAX_STEPS {
            return None;
        }
        let frame = self.frames.pop()?;
        let caller_obj = cur_func
            .param_vars
            .iter()
            .position(|&p| p == base_var)
            .and_then(|p_idx| frame.arg_vars.get(p_idx).copied())
            .or(frame.receiver_var);

        let res = if let (Some(cobj), Some(caller_func)) = (caller_obj, self.ws.get(frame.gid)) {
            self.find_and_eval_key_writer(
                caller_func,
                frame.gid,
                cobj,
                key_hash,
                frame.call_inst_idx,
                frame.call_block_idx,
                depth + 1,
            )
            .or_else(|| self.eval_load_key_from_frames(caller_func, cobj, key_hash, depth + 1))
        } else {
            None
        };

        self.frames.push(frame);
        res
    }

    #[allow(clippy::too_many_arguments)]
    fn find_and_eval_key_writer(
        &mut self,
        func: &'a LoweredFunction,
        gid: u32,
        obj_var: u16,
        key_hash: u64,
        before_inst: u32,
        start_block: u16,
        depth: usize,
    ) -> Option<Vec<EvalPart>> {
        if depth >= MAX_DEPTH || self.steps >= MAX_STEPS {
            return None;
        }
        let aliases = collect_copy_aliases(func, obj_var, before_inst, start_block);

        // Walk backward in current block, then predecessor blocks (BFS), stopping at the latest
        // direct `OP_STORE_KEY` or setter `OP_CALL_SUMMARY` that writes `key_hash`.
        let mut visited: HashSet<u32> = HashSet::new();
        let mut queue: VecDeque<(u32, u32)> = VecDeque::new();
        visited.insert(start_block as u32);
        queue.push_back((start_block as u32, before_inst));

        while let Some((blk_idx, limit_inst)) = queue.pop_front() {
            let Some(blk) = func.blocks.get(blk_idx as usize) else {
                continue;
            };
            let start = blk.inst_start;
            let end = (blk.inst_start + blk.inst_len).min(limit_inst);
            for i in (start..end).rev() {
                let inst = func.insts[i as usize];
                if inst.op == OP_STORE_KEY
                    && inst.aux == 1
                    && inst.imm == key_hash
                    && aliases.contains(&inst.dst)
                {
                    if self.active_defs.insert((gid, i)) {
                        let res = self.eval_var(gid, inst.src2, i, blk_idx as u16, depth + 1);
                        self.active_defs.remove(&(gid, i));
                        return res;
                    }
                    return None;
                }
                if inst.op == OP_CALL_SUMMARY
                    && let Some(cs) = func.call_sites.iter().find(|c| c.inst_idx == i)
                    && (cs.receiver_var.is_some_and(|rv| aliases.contains(&rv))
                        || aliases.contains(&cs.ret_var))
                    && let Some(parts) = self.try_eval_setter_call(gid, cs, key_hash, depth + 1)
                {
                    return Some(parts);
                }
            }
            for pred in block_preds(func, blk_idx) {
                if visited.insert(pred) {
                    let p_end = func
                        .blocks
                        .get(pred as usize)
                        .map_or(0, |b| b.inst_start + b.inst_len);
                    queue.push_back((pred, p_end));
                }
            }
        }
        None
    }

    fn try_eval_setter_call(
        &mut self,
        caller_gid: u32,
        cs: &'a PendingCallSite,
        key_hash: u64,
        depth: usize,
    ) -> Option<Vec<EvalPart>> {
        if depth >= MAX_DEPTH || self.steps >= MAX_STEPS {
            return None;
        }
        for &tgid in cs.resolved_targets.iter().take(2) {
            let Some(callee) = self.ws.get(tgid) else {
                continue;
            };
            if !callee.has_body {
                continue;
            }
            // Find the latest `OP_STORE_KEY { aux: 1, imm: key_hash }` in `callee`.
            let store_opt = callee
                .insts
                .iter()
                .enumerate()
                .rev()
                .find_map(|(idx, inst)| {
                    if inst.op == OP_STORE_KEY && inst.aux == 1 && inst.imm == key_hash {
                        Some((idx as u32, inst.src2))
                    } else {
                        None
                    }
                });
            let Some((store_idx, val_var)) = store_opt else {
                continue;
            };
            let Some(store_blk) = block_of_inst(callee, store_idx) else {
                continue;
            };
            if !self.active_defs.insert((tgid, store_idx)) {
                continue;
            }

            let frame = EvalFrame {
                gid: caller_gid,
                call_inst_idx: cs.inst_idx,
                call_block_idx: cs.block_idx,
                arg_vars: &cs.arg_vars,
                receiver_var: cs.receiver_var,
            };
            let prev_fallback = self.root_fallback;
            if caller_gid == self.root_gid && self.root_fallback.is_none() {
                self.root_fallback = Some((cs.ret_var, cs.block_idx));
            }
            self.frames.push(frame);
            let res = self.eval_var(tgid, val_var, store_idx, store_blk, depth + 1);
            self.frames.pop();
            self.root_fallback = prev_fallback;
            self.active_defs.remove(&(tgid, store_idx));

            if res.is_some() {
                return res;
            }
        }
        None
    }
}

fn is_def_of(inst: &MapleInst, target_var: u16) -> bool {
    if inst.op == OP_CHARSET_GUARD {
        return inst.src1 == target_var || (inst.aux == 1 && inst.dst == target_var);
    }
    inst.dst == target_var
        && matches!(
            inst.op,
            OP_KILL
                | OP_COPY
                | OP_MERGE
                | OP_LOAD_KEY
                | OP_CALL_SUMMARY
                | OP_SOURCE
                | OP_SANITIZE
                | OP_CHARSET_INTERSECT
                | OP_GUARD_SANITIZE
                | OP_CONST_BINOP
        )
}

fn block_of_inst(func: &LoweredFunction, inst_idx: u32) -> Option<u16> {
    let pos = func
        .blocks
        .partition_point(|b| b.inst_start + b.inst_len <= inst_idx);
    let blk = func.blocks.get(pos)?;
    if inst_idx >= blk.inst_start && inst_idx < blk.inst_start + blk.inst_len {
        u16::try_from(pos).ok()
    } else {
        None
    }
}

fn block_preds(func: &LoweredFunction, block_idx: u32) -> Vec<u32> {
    let mut preds = Vec::new();
    for (idx, b) in func.blocks.iter().enumerate() {
        if (b.succ_true != MAPLE_NO_BLOCK && b.succ_true == block_idx)
            || (b.succ_false != MAPLE_NO_BLOCK && b.succ_false == block_idx)
        {
            preds.push(idx as u32);
        }
    }
    preds
}

fn find_reaching_defs(
    func: &LoweredFunction,
    gid: u32,
    target_var: u16,
    before_inst: u32,
    cur_block: u16,
    active_defs: &HashSet<(u32, u32)>,
) -> ReachingDefs {
    let mut out = ReachingDefs {
        defs: Vec::new(),
        hit_cycle: false,
        reached_entry_undef: false,
    };

    // 1. Scan backward inside `cur_block` before `before_inst`.
    if let Some(blk) = func.blocks.get(cur_block as usize) {
        let start = blk.inst_start;
        let end = (blk.inst_start + blk.inst_len).min(before_inst);
        for i in (start..end).rev() {
            if is_def_of(&func.insts[i as usize], target_var) {
                if active_defs.contains(&(gid, i)) {
                    out.hit_cycle = true;
                } else {
                    out.defs.push((i, cur_block));
                }
                return out;
            }
        }
    }

    // 2. Walk predecessor blocks (bounded to 2 non-cyclic reaching defs for CFG merges).
    let mut visited: HashSet<u32> = HashSet::new();
    let mut queue: VecDeque<u32> = VecDeque::new();
    visited.insert(cur_block as u32);

    let initial_preds = block_preds(func, cur_block as u32);
    if initial_preds.is_empty() {
        out.reached_entry_undef = true;
        return out;
    }
    for p in initial_preds {
        if visited.insert(p) {
            queue.push_back(p);
        }
    }

    while let Some(blk_idx) = queue.pop_front() {
        let Some(blk) = func.blocks.get(blk_idx as usize) else {
            continue;
        };
        let start = blk.inst_start;
        let end = blk.inst_start + blk.inst_len;
        let mut found_in_blk = false;
        for i in (start..end).rev() {
            if is_def_of(&func.insts[i as usize], target_var) {
                found_in_blk = true;
                if active_defs.contains(&(gid, i)) {
                    out.hit_cycle = true;
                } else {
                    out.defs.push((i, blk_idx as u16));
                    if out.defs.len() >= 2 {
                        return out;
                    }
                }
                break;
            }
        }
        if !found_in_blk {
            let preds = block_preds(func, blk_idx);
            if preds.is_empty() {
                out.reached_entry_undef = true;
            } else {
                for p in preds {
                    if visited.insert(p) {
                        queue.push_back(p);
                    }
                }
            }
        }
    }

    out
}

/// Collects `obj_var` plus up to 4 backward `OP_COPY` aliases before `before_inst`.
fn collect_copy_aliases(
    func: &LoweredFunction,
    obj_var: u16,
    before_inst: u32,
    start_block: u16,
) -> Vec<u16> {
    let mut aliases = vec![obj_var];
    let mut cur = obj_var;
    let mut cur_inst = before_inst;
    let mut cur_blk = start_block;
    let empty_active = HashSet::new();

    for _ in 0..4 {
        let rd = find_reaching_defs(func, func.func_id, cur, cur_inst, cur_blk, &empty_active);
        let Some(&(def_idx, def_blk)) = rd.defs.first() else {
            break;
        };
        let inst = func.insts[def_idx as usize];
        if inst.op == OP_COPY && !aliases.contains(&inst.src1) {
            aliases.push(inst.src1);
            cur = inst.src1;
            cur_inst = def_idx;
            cur_blk = def_blk;
        } else {
            break;
        }
    }
    aliases
}

fn has_non_empty_const(parts: &[EvalPart]) -> bool {
    parts
        .iter()
        .any(|p| matches!(p, EvalPart::Const(s) if !s.is_empty()))
}

fn has_non_ws_const(parts: &[EvalPart]) -> bool {
    parts
        .iter()
        .any(|p| matches!(p, EvalPart::Const(s) if s.chars().any(|c| !c.is_whitespace())))
}

fn has_hole(parts: &[EvalPart]) -> bool {
    parts.iter().any(|p| matches!(p, EvalPart::Hole { .. }))
}

fn all_holes_in_root(parts: &[EvalPart], root_gid: u32) -> bool {
    parts
        .iter()
        .all(|p| !matches!(p, EvalPart::Hole { gid, .. } if *gid != root_gid))
}

/// Selects the most informative branch result at a CFG merge or multi-return callee:
/// prefers erasure shapes (`non-ws Const + Hole`), then `Hole`-bearing, then `Const`-bearing.
fn pick_best_parts(a: Vec<EvalPart>, b: Vec<EvalPart>) -> Vec<EvalPart> {
    let score = |parts: &[EvalPart]| -> (u8, usize) {
        let has_c = has_non_ws_const(parts);
        let has_h = has_hole(parts);
        let tier = match (has_c, has_h) {
            (true, true) => 3,
            (false, true) => 2,
            (true, false) => 1,
            (false, false) => 0,
        };
        (tier, parts.len())
    };
    if score(&b) > score(&a) { b } else { a }
}

fn materialize(raw_parts: Vec<EvalPart>) -> Option<SymbolicTemplate> {
    // 1. Merge adjacent `Const`, drop empty `Const`, enforce `MAX_TEMPLATE_PARTS` & byte cap.
    let mut normalized: Vec<EvalPart> = Vec::with_capacity(raw_parts.len());
    let mut const_bytes = 0usize;

    for part in raw_parts {
        match part {
            EvalPart::Const(s) => {
                if s.is_empty() || const_bytes >= MAX_TEMPLATE_CONST_BYTES {
                    continue;
                }
                let avail = MAX_TEMPLATE_CONST_BYTES - const_bytes;
                let clipped = clip_utf8(&s, avail);
                if clipped.is_empty() {
                    continue;
                }
                const_bytes += clipped.len();
                if let Some(EvalPart::Const(prev)) = normalized.last_mut() {
                    prev.push_str(clipped);
                } else if normalized.len() < MAX_TEMPLATE_PARTS {
                    normalized.push(EvalPart::Const(clipped.to_string()));
                }
            }
            EvalPart::Hole {
                gid,
                var_id,
                block_idx,
            } => {
                if normalized.len() < MAX_TEMPLATE_PARTS {
                    normalized.push(EvalPart::Hole {
                        gid,
                        var_id,
                        block_idx,
                    });
                }
            }
        }
    }

    if !has_non_ws_const(&normalized) || !has_hole(&normalized) {
        return None;
    }

    // 2. Assign sequential `__MAPLE_H0__`..`__MAPLE_H7__` (reusing `hole_id` for identical `var_id`)
    //    and assemble `const_skeleton` (joining `Const` chunks with `" "` where holes sit).
    let mut template = String::new();
    let mut const_skeleton = String::new();
    let mut holes: Vec<TemplateHole> = Vec::new();

    for part in normalized {
        match part {
            EvalPart::Const(s) => {
                template.push_str(&s);
                const_skeleton.push_str(&s);
            }
            EvalPart::Hole {
                gid,
                var_id,
                block_idx,
            } => {
                let hole_id = if let Some(existing) =
                    holes.iter().find(|h| h.gid == gid && h.var_id == var_id)
                {
                    existing.hole_id
                } else {
                    if holes.len() >= MAX_TEMPLATE_HOLES {
                        return None;
                    }
                    let id = holes.len() as u8;
                    holes.push(TemplateHole {
                        hole_id: id,
                        gid,
                        var_id,
                        block_idx,
                    });
                    id
                };
                template.push_str(&format!("__MAPLE_H{hole_id}__"));
                const_skeleton.push(' ');
            }
        }
    }

    Some(SymbolicTemplate {
        template,
        const_skeleton,
        holes,
    })
}

fn clip_utf8(s: &str, max_bytes: usize) -> &str {
    if s.len() <= max_bytes {
        return s;
    }
    let mut end = max_bytes;
    while end > 0 && !s.is_char_boundary(end) {
        end -= 1;
    }
    &s[..end]
}
