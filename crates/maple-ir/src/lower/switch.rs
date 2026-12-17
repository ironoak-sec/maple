//! Pure syntactic `switch` / `match` lowering with CST section recovery for C, C++, and C#.
//!
//! Recovers complete switch-arm statement lists and exact source ordering for C (`case_statement`
//! and sibling `block_items`), C++ (`switch_statement_list`), and C# (`statements_nonempty` and
//! stacked empty `case` labels) using cached zero-allocation Ironoak parsers, rebasing all
//! re-parsed spans back to original file byte offsets.

use std::cell::RefCell;
use std::collections::HashMap;

use ironoak::{Language, NodeRef, Parser};
use ironoak_hir::{
    BinOp, HirCatch, HirExpr, HirFn, HirLiteral, HirStmt, HirSwitchArm, HirTarget, HirTemplatePart,
    Span, lower_to_hir,
};

use crate::ir::{BlockId, MirInstKind, MirTerm, MirType, Operand, Place, Rvalue};

use super::preproc::is_simple_ident;
use super::stmt::LoopTarget;
use super::{FnBuilder, slice_span, span_tuple};

thread_local! {
    static PARSER_CACHE: RefCell<HashMap<&'static str, Parser<'static>>> =
        RefCell::new(HashMap::new());
}

/// Runs `f` with a thread-local cached [`ironoak::Parser`] for `lang` (zero allocation reuse).
pub(super) fn with_cached_parser<R>(
    lang: &'static str,
    f: impl FnOnce(&mut Parser<'static>) -> R,
) -> Option<R> {
    PARSER_CACHE.with(|cache| {
        let mut map = cache.borrow_mut();
        if !map.contains_key(lang) {
            let language = Language::by_name(lang)?;
            map.insert(lang, Parser::new(language));
        }
        let parser = map.get_mut(lang)?;
        Some(f(parser))
    })
}

struct SwitchSection {
    is_default: bool,
    patterns: Vec<HirExpr>,
    body: Vec<HirStmt>,
    falls_through: bool,
}

impl<'m, 'a> FnBuilder<'m, 'a> {
    pub(super) fn lower_switch(
        &mut self,
        scrutinee: &HirExpr,
        arms: &[HirSwitchArm],
        default: &[HirStmt],
        span: Span,
    ) {
        let scrut_op = self.lower_expr(scrutinee);

        if matches!(self.mctx.lang, "c" | "cpp" | "csharp")
            && slice_span(self.mctx.source, span)
                .trim_start()
                .starts_with("switch")
            && let Some(sections) = extract_switch_sections(self.mctx.lang, self.mctx.source, span)
        {
            self.lower_ordered_sections(scrut_op, &sections);
            return;
        }

        self.lower_hir_switch_arms(scrut_op, arms, default);
    }

    fn lower_ordered_sections(&mut self, scrut_op: Operand, sections: &[SwitchSection]) {
        let exit_bb = self.new_block();
        if sections.is_empty() {
            self.terminate(MirTerm::Goto(exit_bb));
            self.switch_to(exit_bb);
            return;
        }

        let sec_bbs: Vec<BlockId> = (0..sections.len()).map(|_| self.new_block()).collect();
        let default_bb = sections
            .iter()
            .position(|s| s.is_default)
            .map(|i| sec_bbs[i])
            .unwrap_or(exit_bb);

        let case_indices: Vec<usize> = sections
            .iter()
            .enumerate()
            .filter_map(|(i, s)| (!s.is_default).then_some(i))
            .collect();

        // Dispatch chain over all non-default sections in source order.
        if case_indices.is_empty() {
            self.terminate(MirTerm::Goto(default_bb));
        } else {
            for (ci, &sec_idx) in case_indices.iter().enumerate() {
                let next_test_bb = if ci + 1 < case_indices.len() {
                    self.new_block()
                } else {
                    default_bb
                };
                let sec = &sections[sec_idx];
                self.emit_arm_pattern_dispatch(
                    &scrut_op,
                    &sec.patterns,
                    sec_bbs[sec_idx],
                    next_test_bb,
                );
                if ci + 1 < case_indices.len() {
                    self.switch_to(next_test_bb);
                }
            }
        }

        // Push break target (switch does not capture `continue`).
        self.loop_stack.push(LoopTarget {
            label: None,
            break_bb: exit_bb,
            continue_bb: None,
        });

        // Lower section bodies in exact source order, respecting fallthrough.
        for (i, sec) in sections.iter().enumerate() {
            self.switch_to(sec_bbs[i]);
            self.push_scope();
            self.lower_stmts(&sec.body);
            self.pop_scope();
            if !self.terminated {
                if sec.falls_through || sec.body.is_empty() {
                    let next_body = if i + 1 < sections.len() {
                        sec_bbs[i + 1]
                    } else {
                        exit_bb
                    };
                    self.terminate(MirTerm::Goto(next_body));
                } else {
                    self.terminate(MirTerm::Goto(exit_bb));
                }
            }
        }

        self.loop_stack.pop();
        self.switch_to(exit_bb);
    }

    fn lower_hir_switch_arms(
        &mut self,
        scrut_op: Operand,
        arms: &[HirSwitchArm],
        default: &[HirStmt],
    ) {
        let exit_bb = self.new_block();
        let default_bb = if default.is_empty() {
            exit_bb
        } else {
            self.new_block()
        };
        let arm_bbs: Vec<BlockId> = (0..arms.len()).map(|_| self.new_block()).collect();

        if arms.is_empty() {
            self.terminate(MirTerm::Goto(default_bb));
        } else {
            for (i, arm) in arms.iter().enumerate() {
                let next_arm_test = if i + 1 < arms.len() {
                    self.new_block()
                } else {
                    default_bb
                };
                self.emit_arm_pattern_dispatch(&scrut_op, &arm.patterns, arm_bbs[i], next_arm_test);
                if i + 1 < arms.len() {
                    self.switch_to(next_arm_test);
                }
            }
        }

        self.loop_stack.push(LoopTarget {
            label: None,
            break_bb: exit_bb,
            continue_bb: None,
        });

        for (i, arm) in arms.iter().enumerate() {
            self.switch_to(arm_bbs[i]);
            self.push_scope();
            self.lower_stmts(&arm.body);
            self.pop_scope();
            if !self.terminated {
                let stacked_empty = self.mctx.lang == "csharp" && arm.body.is_empty();
                if arm.falls_through || stacked_empty {
                    let next_body = if i + 1 < arms.len() {
                        arm_bbs[i + 1]
                    } else {
                        default_bb
                    };
                    self.terminate(MirTerm::Goto(next_body));
                } else {
                    self.terminate(MirTerm::Goto(exit_bb));
                }
            }
        }

        if !default.is_empty() {
            self.switch_to(default_bb);
            self.push_scope();
            self.lower_stmts(default);
            self.pop_scope();
            if !self.terminated {
                self.terminate(MirTerm::Goto(exit_bb));
            }
        }

        self.loop_stack.pop();
        self.switch_to(exit_bb);
    }

    fn emit_arm_pattern_dispatch(
        &mut self,
        scrut_op: &Operand,
        patterns: &[HirExpr],
        arm_bb: BlockId,
        next_arm_test: BlockId,
    ) {
        if patterns.is_empty() {
            self.terminate(MirTerm::Goto(arm_bb));
            return;
        }
        for (pi, pat) in patterns.iter().enumerate() {
            let is_last_pat = pi + 1 == patterns.len();
            let fail_bb = if is_last_pat {
                next_arm_test
            } else {
                self.new_block()
            };

            if is_wildcard_pattern(pat) {
                self.terminate(MirTerm::Goto(arm_bb));
                break;
            }

            let pat_op = self.lower_expr(pat);
            let psp = span_tuple(pat.span());
            let cmp = self.alloc_temp(MirType::Bool, psp);
            self.emit(
                MirInstKind::Assign {
                    dest: cmp,
                    rvalue: Rvalue::BinaryOp {
                        op: BinOp::Eq,
                        left: scrut_op.clone(),
                        right: pat_op,
                        ty: MirType::Bool,
                    },
                },
                psp,
            );
            self.terminate(MirTerm::Branch {
                cond: Operand::Copy(Place::Local(cmp)),
                then_bb: arm_bb,
                else_bb: fail_bb,
                span: psp,
            });
            if !is_last_pat {
                self.switch_to(fail_bb);
            }
        }
    }
}

fn is_wildcard_pattern(pat: &HirExpr) -> bool {
    matches!(pat, HirExpr::Ident { name, .. } if name == "_")
        || matches!(pat, HirExpr::Raw { text, .. } if text.trim() == "_")
}

// =============================================================================
// CST Switch-Section Extraction (C, C++, C#)
// =============================================================================

struct RawSection {
    is_default: bool,
    pattern_range: Option<(usize, usize)>,
    body_range: Option<(usize, usize)>,
    falls_through: bool,
}

fn extract_switch_sections(
    lang: &'static str,
    source: &str,
    sw_span: Span,
) -> Option<Vec<SwitchSection>> {
    let start = (sw_span.start as usize).min(source.len());
    let end = (sw_span.end as usize).min(source.len());
    if start >= end || !source.is_char_boundary(start) || !source.is_char_boundary(end) {
        return None;
    }
    let slice = &source[start..end];
    let (prefix, suffix) = match lang {
        "c" => ("void __maple_sw__(void) {\n", "\n}"),
        "cpp" => ("void __maple_sw__() {\n", "\n}"),
        "csharp" => ("class __MapleSw__ { void __m__() {\n", "\n} }"),
        _ => return None,
    };
    let wrapped = format!("{prefix}{slice}{suffix}");
    let prefix_len = prefix.len();

    let raw_sections = with_cached_parser(lang, |parser| {
        let tree = parser.parse(&wrapped).ok()?;
        let root = tree.root();
        match lang {
            "c" => collect_c_sections(root, prefix_len, start, end),
            "cpp" => collect_cpp_sections(root, prefix_len, start, end),
            "csharp" => collect_csharp_sections(root, prefix_len, start, end),
            _ => None,
        }
    })??;

    let mut out = Vec::with_capacity(raw_sections.len());
    for raw in raw_sections {
        let mut patterns = Vec::new();
        let mut is_default = raw.is_default;
        if let Some(pr) = raw.pattern_range
            && let Some(pat_expr) = parse_expr_fragment(lang, source, pr)
        {
            if is_wildcard_pattern(&pat_expr) {
                is_default = true;
            } else {
                patterns.push(pat_expr);
            }
        }
        let body = match raw.body_range {
            Some(br) if br.0 < br.1 => parse_stmt_fragment(lang, source, br).unwrap_or_default(),
            _ => Vec::new(),
        };
        out.push(SwitchSection {
            is_default,
            patterns,
            body,
            falls_through: raw.falls_through,
        });
    }
    Some(out)
}

fn map_range(
    range: std::ops::Range<usize>,
    prefix_len: usize,
    orig_start: usize,
    orig_end: usize,
) -> Option<(usize, usize)> {
    if range.start < prefix_len || range.end < prefix_len {
        return None;
    }
    let s = (orig_start + (range.start - prefix_len)).min(orig_end);
    let e = (orig_start + (range.end - prefix_len)).min(orig_end);
    (s <= e).then_some((s, e))
}

// --- C switch CST extraction -------------------------------------------------

fn collect_c_sections(
    root: NodeRef<'_, '_>,
    prefix_len: usize,
    orig_start: usize,
    orig_end: usize,
) -> Option<Vec<RawSection>> {
    let sw = find_first_kind(root, &["switch_statement", "unmatched_switch_statement"])?;
    let body = find_first_kind(sw, &["compound_statement"])?;
    let mut items = Vec::new();
    for ch in body.children() {
        if ch.kind() == "block_items" {
            flatten_left_recursive(ch, "block_items", &mut items);
        }
    }

    let mut sections: Vec<RawSection> = Vec::new();
    for item in items {
        process_c_switch_item(item, prefix_len, orig_start, orig_end, &mut sections);
    }
    Some(sections)
}

fn process_c_switch_item(
    node: NodeRef<'_, '_>,
    prefix_len: usize,
    orig_start: usize,
    orig_end: usize,
    sections: &mut Vec<RawSection>,
) {
    if let Some(case_node) = unwrap_c_case_node(node) {
        let mut is_default = false;
        let mut pat_range = None;
        let mut saw_colon = false;
        let mut trailing_stmt = None;
        for ch in case_node.children() {
            let k = ch.kind();
            if !saw_colon {
                if k == "default" {
                    is_default = true;
                } else if k == ":" {
                    saw_colon = true;
                } else if k != "case" && !ch.byte_range().is_empty() && pat_range.is_none() {
                    pat_range = map_range(ch.byte_range(), prefix_len, orig_start, orig_end);
                }
            } else if !ch.byte_range().is_empty() && trailing_stmt.is_none() {
                trailing_stmt = Some(ch);
            }
        }
        sections.push(RawSection {
            is_default,
            pattern_range: (!is_default).then_some(pat_range).flatten(),
            body_range: None,
            falls_through: true,
        });
        if let Some(stmt_node) = trailing_stmt {
            process_c_switch_item(stmt_node, prefix_len, orig_start, orig_end, sections);
        }
        return;
    }

    if let Some(cur) = sections.last_mut()
        && let Some((s, e)) = map_range(node.byte_range(), prefix_len, orig_start, orig_end)
        && s < e
    {
        cur.body_range = Some(match cur.body_range {
            Some((prev_s, prev_e)) => (prev_s.min(s), prev_e.max(e)),
            None => (s, e),
        });
    }
}

fn unwrap_c_case_node<'t, 'g>(mut node: NodeRef<'t, 'g>) -> Option<NodeRef<'t, 'g>> {
    loop {
        match node.kind() {
            "case_statement" | "unmatched_case_statement" => return Some(node),
            "statement"
            | "matched_statement"
            | "unmatched_statement"
            | "unconditional_matched_statement"
            | "unconditional_unmatched_statement" => {
                let mut next = None;
                for ch in node.children() {
                    if !ch.byte_range().is_empty() {
                        next = Some(ch);
                        break;
                    }
                }
                node = next?;
            }
            _ => return None,
        }
    }
}

// --- C++ switch CST extraction -----------------------------------------------

fn collect_cpp_sections(
    root: NodeRef<'_, '_>,
    prefix_len: usize,
    orig_start: usize,
    orig_end: usize,
) -> Option<Vec<RawSection>> {
    let sw = find_first_kind(root, &["switch_statement"])?;
    let mut section_nodes = Vec::new();
    for ch in sw.children() {
        if ch.kind() == "switch_section_list" {
            flatten_left_recursive(ch, "switch_section_list", &mut section_nodes);
        }
    }

    let mut sections = Vec::with_capacity(section_nodes.len());
    for sec in section_nodes {
        if sec.kind() != "switch_section" {
            continue;
        }
        let mut is_default = false;
        let mut pat_range = None;
        let mut body_range = None;
        let mut saw_case = false;
        let mut saw_colon = false;
        for ch in sec.children() {
            let k = ch.kind();
            if !saw_colon {
                if k == "keyword_default" {
                    is_default = true;
                } else if k == "keyword_case" {
                    saw_case = true;
                } else if k == ":" {
                    saw_colon = true;
                } else if saw_case && !ch.byte_range().is_empty() && pat_range.is_none() {
                    pat_range = map_range(ch.byte_range(), prefix_len, orig_start, orig_end);
                }
            } else if k == "switch_statement_list" && !ch.byte_range().is_empty() {
                body_range = map_range(ch.byte_range(), prefix_len, orig_start, orig_end);
            }
        }
        sections.push(RawSection {
            is_default,
            pattern_range: (!is_default).then_some(pat_range).flatten(),
            body_range,
            falls_through: true,
        });
    }
    Some(sections)
}

// --- C# switch CST extraction ------------------------------------------------

fn collect_csharp_sections(
    root: NodeRef<'_, '_>,
    prefix_len: usize,
    orig_start: usize,
    orig_end: usize,
) -> Option<Vec<RawSection>> {
    let sw_list = find_first_kind(root, &["switch_sections"])?;
    let mut section_nodes = Vec::new();
    flatten_left_recursive(sw_list, "switch_sections", &mut section_nodes);

    let mut sections = Vec::with_capacity(section_nodes.len());
    for sec in section_nodes {
        if sec.kind() != "switch_section" {
            continue;
        }
        let mut is_default = false;
        let mut pat_range = None;
        let mut body_range = None;
        for ch in sec.children() {
            match ch.kind() {
                "switch_label" => {
                    for lch in ch.children() {
                        match lch.kind() {
                            "default" => is_default = true,
                            "case_pattern" if !lch.byte_range().is_empty() => {
                                pat_range =
                                    map_range(lch.byte_range(), prefix_len, orig_start, orig_end);
                            }
                            _ => {}
                        }
                    }
                }
                "statements_nonempty" if !ch.byte_range().is_empty() => {
                    body_range = map_range(ch.byte_range(), prefix_len, orig_start, orig_end);
                }
                _ => {}
            }
        }
        let falls_through = body_range.is_none();
        sections.push(RawSection {
            is_default,
            pattern_range: (!is_default).then_some(pat_range).flatten(),
            body_range,
            falls_through,
        });
    }
    Some(sections)
}

// --- Shared CST helpers ------------------------------------------------------

fn find_first_kind<'t, 'g>(node: NodeRef<'t, 'g>, kinds: &[&str]) -> Option<NodeRef<'t, 'g>> {
    if kinds.contains(&node.kind()) {
        return Some(node);
    }
    for ch in node.children() {
        if let Some(found) = find_first_kind(ch, kinds) {
            return Some(found);
        }
    }
    None
}

fn flatten_left_recursive<'t, 'g>(
    node: NodeRef<'t, 'g>,
    list_kind: &str,
    out: &mut Vec<NodeRef<'t, 'g>>,
) {
    if node.kind() == list_kind {
        for ch in node.children() {
            if !ch.byte_range().is_empty() {
                flatten_left_recursive(ch, list_kind, out);
            }
        }
    } else {
        out.push(node);
    }
}

// =============================================================================
// Fragment Re-Parsing & Exact Span Rebasing
// =============================================================================

fn parse_stmt_fragment(
    lang: &'static str,
    source: &str,
    body_range: (usize, usize),
) -> Option<Vec<HirStmt>> {
    let (start, end) = body_range;
    if start >= end || !source.is_char_boundary(start) || !source.is_char_boundary(end) {
        return Some(Vec::new());
    }
    let fragment = &source[start..end];
    if fragment.trim().is_empty() {
        return Some(Vec::new());
    }
    let (prefix, suffix) = match lang {
        "c" => ("void __maple_arm__(void) {\n", "\n}"),
        "cpp" => ("void __maple_arm__() {\n", "\n}"),
        "csharp" => ("class __MapleArm__ { void __m__() {\n", "\n} }"),
        _ => return None,
    };
    let wrapped = format!("{prefix}{fragment}{suffix}");
    let prefix_len = prefix.len();

    let mut stmts = with_cached_parser(lang, |parser| {
        let tree = parser.parse(&wrapped).ok()?;
        let hir = lower_to_hir(lang, &tree, &wrapped);
        match lang {
            "csharp" => hir
                .classes
                .into_iter()
                .next()
                .and_then(|c| c.methods.into_iter().next())
                .map(|m| m.body),
            _ => hir.functions.into_iter().next().map(|f| f.body),
        }
    })??;

    rebase_stmts(&mut stmts, prefix_len, start, end);
    Some(stmts)
}

fn parse_expr_fragment(
    lang: &'static str,
    source: &str,
    expr_range: (usize, usize),
) -> Option<HirExpr> {
    let (start, end) = expr_range;
    if start >= end || !source.is_char_boundary(start) || !source.is_char_boundary(end) {
        return None;
    }
    let raw = &source[start..end];
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return None;
    }
    let sp = Span::new(start as u32, end as u32);

    // Fast path for integer literals, simple char literals, simple string literals, and identifiers.
    if let Some(n) = parse_simple_int(trimmed) {
        return Some(HirExpr::Lit {
            value: HirLiteral::Int(n),
            span: sp,
        });
    }
    if trimmed == "true" {
        return Some(HirExpr::Lit {
            value: HirLiteral::Bool(true),
            span: sp,
        });
    }
    if trimmed == "false" {
        return Some(HirExpr::Lit {
            value: HirLiteral::Bool(false),
            span: sp,
        });
    }
    if matches!(trimmed, "null" | "NULL" | "nullptr") {
        return Some(HirExpr::Lit {
            value: HirLiteral::Null,
            span: sp,
        });
    }
    if trimmed.len() == 3 && trimmed.starts_with('\'') && trimmed.ends_with('\'') {
        let ch = trimmed.as_bytes()[1] as i64;
        return Some(HirExpr::Lit {
            value: HirLiteral::Int(ch),
            span: sp,
        });
    }
    if trimmed.len() >= 2
        && trimmed.starts_with('"')
        && trimmed.ends_with('"')
        && !trimmed[1..trimmed.len() - 1].contains(['\\', '"'])
    {
        return Some(HirExpr::Lit {
            value: HirLiteral::Str(trimmed[1..trimmed.len() - 1].to_string()),
            span: sp,
        });
    }
    if is_simple_ident(trimmed) {
        return Some(HirExpr::Ident {
            name: trimmed.to_string(),
            span: sp,
        });
    }

    // General fallback: parse compound pattern expression (e.g. `Enum.Val`, `Enum::Val`, `1 + 2`).
    let (prefix, suffix) = match lang {
        "c" => ("int __maple_p__(void) { return (", "); }"),
        "cpp" => ("int __maple_p__() { return (", "); }"),
        "csharp" => ("class __MapleP__ { object __m__() { return (", "); } }"),
        _ => return None,
    };
    let wrapped = format!("{prefix}{raw}{suffix}");
    let prefix_len = prefix.len();
    let mut expr = with_cached_parser(lang, |parser| {
        let tree = parser.parse(&wrapped).ok()?;
        let hir = lower_to_hir(lang, &tree, &wrapped);
        let body = match lang {
            "csharp" => hir
                .classes
                .into_iter()
                .next()
                .and_then(|c| c.methods.into_iter().next())
                .map(|m| m.body),
            _ => hir.functions.into_iter().next().map(|f| f.body),
        }?;
        body.into_iter().find_map(|s| match s {
            HirStmt::Return { value, .. } => value,
            _ => None,
        })
    })??;
    rebase_expr(&mut expr, prefix_len, start, end);
    Some(expr)
}

fn parse_simple_int(s: &str) -> Option<i64> {
    let (neg, body) = if let Some(rest) = s.strip_prefix('-') {
        (true, rest.trim_start())
    } else if let Some(rest) = s.strip_prefix('+') {
        (false, rest.trim_start())
    } else {
        (false, s)
    };
    let clean = body.trim_end_matches(['u', 'U', 'l', 'L']);
    if clean.is_empty() {
        return None;
    }
    let val = if let Some(hex) = clean
        .strip_prefix("0x")
        .or_else(|| clean.strip_prefix("0X"))
    {
        i64::from_str_radix(hex, 16).ok()?
    } else if let Some(bin) = clean
        .strip_prefix("0b")
        .or_else(|| clean.strip_prefix("0B"))
    {
        i64::from_str_radix(bin, 2).ok()?
    } else {
        clean.parse::<i64>().ok()?
    };
    Some(if neg { val.wrapping_neg() } else { val })
}

fn rebase_span(sp: &mut Span, prefix_len: usize, orig_start: usize, orig_end: usize) {
    let s = (orig_start + (sp.start as usize).saturating_sub(prefix_len)).min(orig_end);
    let e = (orig_start + (sp.end as usize).saturating_sub(prefix_len)).min(orig_end);
    sp.start = s as u32;
    sp.end = e.max(s) as u32;
}

fn rebase_stmts(stmts: &mut [HirStmt], prefix_len: usize, orig_start: usize, orig_end: usize) {
    for stmt in stmts {
        rebase_stmt(stmt, prefix_len, orig_start, orig_end);
    }
}

fn rebase_stmt(stmt: &mut HirStmt, prefix_len: usize, orig_start: usize, orig_end: usize) {
    match stmt {
        HirStmt::VarDecl {
            target, init, span, ..
        } => {
            rebase_target(target, prefix_len, orig_start, orig_end);
            if let Some(e) = init {
                rebase_expr(e, prefix_len, orig_start, orig_end);
            }
            rebase_span(span, prefix_len, orig_start, orig_end);
        }
        HirStmt::Assign {
            target,
            value,
            span,
            ..
        } => {
            rebase_target(target, prefix_len, orig_start, orig_end);
            rebase_expr(value, prefix_len, orig_start, orig_end);
            rebase_span(span, prefix_len, orig_start, orig_end);
        }
        HirStmt::Expr { expr, span } => {
            rebase_expr(expr, prefix_len, orig_start, orig_end);
            rebase_span(span, prefix_len, orig_start, orig_end);
        }
        HirStmt::If {
            cond,
            then_body,
            else_body,
            span,
        } => {
            rebase_expr(cond, prefix_len, orig_start, orig_end);
            rebase_stmts(then_body, prefix_len, orig_start, orig_end);
            rebase_stmts(else_body, prefix_len, orig_start, orig_end);
            rebase_span(span, prefix_len, orig_start, orig_end);
        }
        HirStmt::Switch {
            scrutinee,
            arms,
            default,
            span,
        } => {
            rebase_expr(scrutinee, prefix_len, orig_start, orig_end);
            for arm in arms {
                for p in &mut arm.patterns {
                    rebase_expr(p, prefix_len, orig_start, orig_end);
                }
                rebase_stmts(&mut arm.body, prefix_len, orig_start, orig_end);
                rebase_span(&mut arm.span, prefix_len, orig_start, orig_end);
            }
            rebase_stmts(default, prefix_len, orig_start, orig_end);
            rebase_span(span, prefix_len, orig_start, orig_end);
        }
        HirStmt::Loop {
            init,
            cond,
            update,
            iter_var,
            iter_expr,
            body,
            span,
            ..
        } => {
            if let Some(s) = init {
                rebase_stmt(s, prefix_len, orig_start, orig_end);
            }
            if let Some(e) = cond {
                rebase_expr(e, prefix_len, orig_start, orig_end);
            }
            if let Some(s) = update {
                rebase_stmt(s, prefix_len, orig_start, orig_end);
            }
            if let Some(t) = iter_var {
                rebase_target(t, prefix_len, orig_start, orig_end);
            }
            if let Some(e) = iter_expr {
                rebase_expr(e, prefix_len, orig_start, orig_end);
            }
            rebase_stmts(body, prefix_len, orig_start, orig_end);
            rebase_span(span, prefix_len, orig_start, orig_end);
        }
        HirStmt::Try {
            body,
            catches,
            finally,
            span,
        } => {
            rebase_stmts(body, prefix_len, orig_start, orig_end);
            for HirCatch {
                body: cb,
                span: csp,
                ..
            } in catches
            {
                rebase_stmts(cb, prefix_len, orig_start, orig_end);
                rebase_span(csp, prefix_len, orig_start, orig_end);
            }
            rebase_stmts(finally, prefix_len, orig_start, orig_end);
            rebase_span(span, prefix_len, orig_start, orig_end);
        }
        HirStmt::Return { value, span } | HirStmt::Throw { value, span } => {
            if let Some(e) = value {
                rebase_expr(e, prefix_len, orig_start, orig_end);
            }
            rebase_span(span, prefix_len, orig_start, orig_end);
        }
        HirStmt::Break { span, .. } | HirStmt::Continue { span, .. } => {
            rebase_span(span, prefix_len, orig_start, orig_end);
        }
        HirStmt::Block { stmts, span } => {
            rebase_stmts(stmts, prefix_len, orig_start, orig_end);
            rebase_span(span, prefix_len, orig_start, orig_end);
        }
        HirStmt::LocalFn(hf) => rebase_fn(hf, prefix_len, orig_start, orig_end),
    }
}

fn rebase_fn(hf: &mut HirFn, prefix_len: usize, orig_start: usize, orig_end: usize) {
    for p in &mut hf.params {
        if let Some(d) = &mut p.default {
            rebase_expr(d, prefix_len, orig_start, orig_end);
        }
        rebase_span(&mut p.span, prefix_len, orig_start, orig_end);
    }
    rebase_stmts(&mut hf.body, prefix_len, orig_start, orig_end);
    rebase_span(&mut hf.span, prefix_len, orig_start, orig_end);
}

fn rebase_target(target: &mut HirTarget, prefix_len: usize, orig_start: usize, orig_end: usize) {
    match target {
        HirTarget::Ident(_) | HirTarget::Wildcard => {}
        HirTarget::Field { base, .. } => rebase_expr(base, prefix_len, orig_start, orig_end),
        HirTarget::Index { base, index } => {
            rebase_expr(base, prefix_len, orig_start, orig_end);
            rebase_expr(index, prefix_len, orig_start, orig_end);
        }
        HirTarget::Destructure(items) => {
            for item in items {
                rebase_target(item, prefix_len, orig_start, orig_end);
            }
        }
    }
}

fn rebase_expr(expr: &mut HirExpr, prefix_len: usize, orig_start: usize, orig_end: usize) {
    match expr {
        HirExpr::Lit { span, .. } | HirExpr::Ident { span, .. } | HirExpr::Raw { span, .. } => {
            rebase_span(span, prefix_len, orig_start, orig_end);
        }
        HirExpr::Field { base, span, .. } => {
            rebase_expr(base, prefix_len, orig_start, orig_end);
            rebase_span(span, prefix_len, orig_start, orig_end);
        }
        HirExpr::Index {
            base, index, span, ..
        } => {
            rebase_expr(base, prefix_len, orig_start, orig_end);
            rebase_expr(index, prefix_len, orig_start, orig_end);
            rebase_span(span, prefix_len, orig_start, orig_end);
        }
        HirExpr::Unary { operand, span, .. }
        | HirExpr::Cast {
            expr: operand,
            span,
            ..
        }
        | HirExpr::AddressOf {
            expr: operand,
            span,
        }
        | HirExpr::Deref {
            expr: operand,
            span,
        } => {
            rebase_expr(operand, prefix_len, orig_start, orig_end);
            rebase_span(span, prefix_len, orig_start, orig_end);
        }
        HirExpr::Binary {
            left, right, span, ..
        } => {
            rebase_expr(left, prefix_len, orig_start, orig_end);
            rebase_expr(right, prefix_len, orig_start, orig_end);
            rebase_span(span, prefix_len, orig_start, orig_end);
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            span,
        } => {
            rebase_expr(cond, prefix_len, orig_start, orig_end);
            rebase_expr(then_expr, prefix_len, orig_start, orig_end);
            rebase_expr(else_expr, prefix_len, orig_start, orig_end);
            rebase_span(span, prefix_len, orig_start, orig_end);
        }
        HirExpr::Call {
            callee, args, span, ..
        } => {
            rebase_expr(callee, prefix_len, orig_start, orig_end);
            for arg in args {
                rebase_expr(&mut arg.value, prefix_len, orig_start, orig_end);
            }
            rebase_span(span, prefix_len, orig_start, orig_end);
        }
        HirExpr::Template { parts, span } => {
            for part in parts {
                if let HirTemplatePart::Expr(e) = part {
                    rebase_expr(e, prefix_len, orig_start, orig_end);
                }
            }
            rebase_span(span, prefix_len, orig_start, orig_end);
        }
        HirExpr::List { elements, span } => {
            for e in elements {
                rebase_expr(e, prefix_len, orig_start, orig_end);
            }
            rebase_span(span, prefix_len, orig_start, orig_end);
        }
        HirExpr::Map { entries, span } => {
            for (k, v) in entries {
                if let Some(ke) = k {
                    rebase_expr(ke, prefix_len, orig_start, orig_end);
                }
                rebase_expr(v, prefix_len, orig_start, orig_end);
            }
            rebase_span(span, prefix_len, orig_start, orig_end);
        }
        HirExpr::Closure {
            params, body, span, ..
        } => {
            for p in params {
                if let Some(d) = &mut p.default {
                    rebase_expr(d, prefix_len, orig_start, orig_end);
                }
                rebase_span(&mut p.span, prefix_len, orig_start, orig_end);
            }
            rebase_stmts(body, prefix_len, orig_start, orig_end);
            rebase_span(span, prefix_len, orig_start, orig_end);
        }
        HirExpr::AssignExpr {
            target,
            value,
            span,
            ..
        } => {
            rebase_target(target, prefix_len, orig_start, orig_end);
            rebase_expr(value, prefix_len, orig_start, orig_end);
            rebase_span(span, prefix_len, orig_start, orig_end);
        }
    }
}
