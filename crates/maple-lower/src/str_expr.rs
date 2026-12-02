//! First-class bounded symbolic string expression (`StrExpr`) IR.
//!
//! Preserves exact compile-time constant chunks (`StrPart::Const`) and per-variable
//! dynamic holes (`StrPart::Hole { var_id }`) across assignments, CFG branches,
//! class fields, and cross-file function calls (`StrPart::Param { param_idx }`).
//!
//! All algebraic operations enforce strict size bounds (`STR_EXPR_MAX_PARTS`,
//! `STR_EXPR_MAX_CONST_BYTES`, `STR_EXPR_MAX_HOLES`) so symbolic composition never
//! suffers exponential blowup even on pathological or cyclic call graphs.

/// Maximum number of parts retained in a single [`StrExpr`].
pub const STR_EXPR_MAX_PARTS: usize = 32;

/// Maximum total byte length of all [`StrPart::Const`] chunks inside a single [`StrExpr`].
pub const STR_EXPR_MAX_CONST_BYTES: usize = 1024;

/// Maximum number of distinct dynamic hole registers materialized in a [`MaterializedTemplate`].
pub const STR_EXPR_MAX_HOLES: usize = 8;

/// One atomic component of a symbolic string expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StrPart {
    /// Compile-time programmer constant (`co_consts` / `.rodata`).
    Const(String),
    /// Dynamic runtime value from local register `var_id` (each hole keeps its own
    /// independent `taint_mask` and `MapleCharSet128` from `SolverScratch`).
    Hole { var_id: u16 },
    /// Formal parameter slot `param_idx` (for cross-file `ret_str_expr` summaries).
    Param { param_idx: u8 },
    /// Class/receiver instance field placeholder (for cross-file OOP builder summaries).
    Field { field_name: String },
}

/// Bounded symbolic string expression tree flattened into normalized parts.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct StrExpr {
    pub parts: Vec<StrPart>,
}

/// Flattened multi-hole template ready for `maple_verify::verify_multi_hole_sink`
/// and `maple_verify::detect_and_verify_erasure_shape`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaterializedTemplate {
    /// Full template string with `__MAPLE_H0__` .. `__MAPLE_H7__` sentinels.
    pub template: String,
    /// Concatenation of ONLY the compile-time `Const` parts (separated by spaces where holes sit),
    /// so shape detectors NEVER false-match words inside untrusted holes.
    pub const_skeleton: String,
    /// Ordered unique `(hole_id, var_id)` bindings corresponding to `__MAPLE_H{hole_id}__`.
    pub hole_vars: Vec<(u8, u16)>,
}

/// Symbolic string expression captured at a known sink (`OP_SINK`) or escaping call (`OP_CALL_SUMMARY`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SinkStrExpr {
    /// Global instruction index in `LoweredFunction::insts` (for known `OP_SINK` or `OP_CALL_SUMMARY`).
    pub inst_idx: u32,
    /// Basic block index in `LoweredFunction::blocks` (for O(1) `SolverScratch::block_out_slot`).
    pub block_idx: u16,
    /// Assembled symbolic string expression with per-variable `Hole`s.
    pub expr: StrExpr,
    /// `Some(rule_id)` if attached to a known catalog sink (`OP_SINK`), or `None` if attached to an
    /// escaping unknown/uncatalogued call for zero-catalog two-compiler shape detection.
    pub known_rule_id: Option<u32>,
    /// Name of callee (for diagnostic trace clarity and excluding harmless logger/formatter calls).
    pub callee_name: String,
    /// Source byte span of the sink/call.
    pub span: (u32, u32),
}

impl StrExpr {
    /// Constructs a constant symbolic string capped at [`STR_EXPR_MAX_CONST_BYTES`].
    pub fn const_str(s: &str) -> Self {
        if s.is_empty() {
            return Self::default();
        }
        let capped = truncate_utf8(s, STR_EXPR_MAX_CONST_BYTES);
        Self {
            parts: vec![StrPart::Const(capped.to_string())],
        }
    }

    /// Constructs a single dynamic hole referencing local register `var_id`.
    pub fn hole(var_id: u16) -> Self {
        Self {
            parts: vec![StrPart::Hole { var_id }],
        }
    }

    /// Constructs a formal parameter placeholder for cross-file summaries.
    pub fn param(param_idx: u8) -> Self {
        Self {
            parts: vec![StrPart::Param { param_idx }],
        }
    }

    /// Constructs a class/receiver field placeholder for cross-file builder summaries.
    pub fn field(field_name: &str) -> Self {
        Self {
            parts: vec![StrPart::Field {
                field_name: field_name.to_string(),
            }],
        }
    }

    /// Normalizes `parts` by merging adjacent `Const` parts, dropping empty `Const`s,
    /// and enforcing [`STR_EXPR_MAX_PARTS`] and [`STR_EXPR_MAX_CONST_BYTES`] gracefully.
    pub fn from_parts(parts: Vec<StrPart>) -> Self {
        let mut out: Vec<StrPart> = Vec::with_capacity(parts.len().min(STR_EXPR_MAX_PARTS));
        let mut const_bytes: usize = 0;

        for part in parts {
            match part {
                StrPart::Const(s) => {
                    if s.is_empty() {
                        continue;
                    }
                    let remaining = STR_EXPR_MAX_CONST_BYTES.saturating_sub(const_bytes);
                    if remaining == 0 {
                        continue;
                    }
                    let chunk = truncate_utf8(&s, remaining);
                    if chunk.is_empty() {
                        continue;
                    }
                    if let Some(StrPart::Const(prev)) = out.last_mut() {
                        prev.push_str(chunk);
                        const_bytes += chunk.len();
                    } else if out.len() < STR_EXPR_MAX_PARTS {
                        const_bytes += chunk.len();
                        out.push(StrPart::Const(chunk.to_string()));
                    }
                }
                StrPart::Hole { var_id } => {
                    if out.len() < STR_EXPR_MAX_PARTS {
                        out.push(StrPart::Hole { var_id });
                    }
                }
                StrPart::Param { param_idx } => {
                    if out.len() < STR_EXPR_MAX_PARTS {
                        out.push(StrPart::Param { param_idx });
                    }
                }
                StrPart::Field { field_name } => {
                    if out.len() < STR_EXPR_MAX_PARTS {
                        out.push(StrPart::Field { field_name });
                    }
                }
            }
        }

        Self { parts: out }
    }

    /// Concatenates `self` and `other`, automatically merging adjacent `Const` parts
    /// and respecting [`STR_EXPR_MAX_PARTS`] and [`STR_EXPR_MAX_CONST_BYTES`].
    pub fn concat(&self, other: &Self) -> Self {
        let mut combined = Vec::with_capacity(self.parts.len() + other.parts.len());
        combined.extend(self.parts.iter().cloned());
        combined.extend(other.parts.iter().cloned());
        Self::from_parts(combined)
    }

    /// Returns `true` if this expression contains at least one non-whitespace `Const` part.
    pub fn has_const(&self) -> bool {
        self.parts
            .iter()
            .any(|p| matches!(p, StrPart::Const(s) if !s.trim().is_empty()))
    }

    /// Returns `true` if this expression contains at least one `Hole` part.
    pub fn has_hole(&self) -> bool {
        self.parts.iter().any(|p| matches!(p, StrPart::Hole { .. }))
    }

    /// Returns `true` if this expression contains at least one formal `Param` part.
    pub fn has_param(&self) -> bool {
        self.parts
            .iter()
            .any(|p| matches!(p, StrPart::Param { .. }))
    }

    /// Returns `true` if this expression contains at least one instance `Field` placeholder.
    pub fn has_field(&self) -> bool {
        self.parts
            .iter()
            .any(|p| matches!(p, StrPart::Field { .. }))
    }

    /// Returns the number of `Hole` parts in this expression.
    pub fn hole_count(&self) -> usize {
        self.parts
            .iter()
            .filter(|p| matches!(p, StrPart::Hole { .. }))
            .count()
    }

    /// Returns `true` if the compile-time `Const` skeleton contains potential HTML/XML tag
    /// markup (`<` opening a tag or dynamic tag followed by `>`), excluding SQL/URL/prose strings.
    pub fn has_html_markup(&self) -> bool {
        let mut has_tag_open = false;
        let mut has_gt = false;
        for (idx, part) in self.parts.iter().enumerate() {
            if let StrPart::Const(s) = part {
                if s.contains('>') {
                    has_gt = true;
                }
                let bytes = s.as_bytes();
                for (i, &b) in bytes.iter().enumerate() {
                    if b == b'<' {
                        if let Some(&next) = bytes.get(i + 1) {
                            if next.is_ascii_alphabetic() || next == b'/' || next == b'!' {
                                has_tag_open = true;
                            }
                        } else if matches!(
                            self.parts.get(idx + 1),
                            Some(StrPart::Hole { .. } | StrPart::Param { .. })
                        ) {
                            // Dynamic tag name `<__MAPLE_H0__>`
                            has_tag_open = true;
                        }
                    }
                }
                if has_tag_open && has_gt {
                    return true;
                }
            }
        }
        false
    }

    /// Returns `true` if this expression mixes compile-time constant text with at least one dynamic hole.
    pub fn is_erasure_shape(&self) -> bool {
        self.has_const() && self.has_hole()
    }

    /// Returns `Some(var_id)` if this expression consists solely of a single `Hole { var_id }`.
    pub fn sole_hole(&self) -> Option<u16> {
        match self.parts.as_slice() {
            [StrPart::Hole { var_id }] => Some(*var_id),
            _ => None,
        }
    }

    /// Returns `true` if any `Hole` in this expression references `target_var`.
    pub fn contains_hole(&self, target_var: u16) -> bool {
        self.parts
            .iter()
            .any(|p| matches!(p, StrPart::Hole { var_id } if *var_id == target_var))
    }

    /// Converts every `Hole { var_id }` matching `param_vars[i]` into `Param { param_idx: i as u8 }`,
    /// producing a reusable cross-file return summary.
    pub fn bind_params(&self, param_vars: &[u16]) -> Self {
        let mut out = Vec::with_capacity(self.parts.len());
        for part in &self.parts {
            match *part {
                StrPart::Hole { var_id } => {
                    if let Some(pos) = param_vars.iter().position(|&pv| pv == var_id)
                        && let Ok(pidx) = u8::try_from(pos)
                    {
                        out.push(StrPart::Param { param_idx: pidx });
                    } else {
                        out.push(StrPart::Hole { var_id });
                    }
                }
                ref other => out.push(other.clone()),
            }
        }
        Self::from_parts(out)
    }

    /// Substitutes each `Param { param_idx }` with caller's `arg_exprs[i]` if available,
    /// otherwise `Hole { var_id: arg_vars[i] }`.
    pub fn instantiate(&self, arg_exprs: &[Option<&StrExpr>], arg_vars: &[u16]) -> Self {
        let mut out = Vec::with_capacity(self.parts.len());
        for part in &self.parts {
            match part {
                StrPart::Param { param_idx } => {
                    let idx = *param_idx as usize;
                    if let Some(Some(arg_expr)) = arg_exprs.get(idx) {
                        out.extend(arg_expr.parts.iter().cloned());
                    } else if let Some(&av) = arg_vars.get(idx) {
                        out.push(StrPart::Hole { var_id: av });
                    }
                }
                other => out.push(other.clone()),
            }
        }
        Self::from_parts(out)
    }

    /// Instantiates a callee's `ret_str_expr` into a caller's register namespace:
    /// - `Param { param_idx }` -> caller's `arg_exprs[i]` or `Hole { var_id: arg_vars[i] }`.
    /// - Callee-local `Hole { .. }` -> `Hole { var_id: fallback_ret_var }` so callee-local
    ///   register IDs never alias unrelated registers in the caller.
    pub fn instantiate_for_call(
        &self,
        arg_exprs: &[Option<&StrExpr>],
        arg_vars: &[u16],
        fallback_ret_var: u16,
    ) -> Self {
        let mut out = Vec::with_capacity(self.parts.len());
        for part in &self.parts {
            match part {
                StrPart::Param { param_idx } => {
                    let idx = *param_idx as usize;
                    if let Some(Some(arg_expr)) = arg_exprs.get(idx) {
                        out.extend(arg_expr.parts.iter().cloned());
                    } else if let Some(&av) = arg_vars.get(idx) {
                        out.push(StrPart::Hole { var_id: av });
                    }
                }
                StrPart::Hole { .. } => {
                    out.push(StrPart::Hole {
                        var_id: fallback_ret_var,
                    });
                }
                StrPart::Const(s) => out.push(StrPart::Const(s.clone())),
                StrPart::Field { field_name } => out.push(StrPart::Field {
                    field_name: field_name.clone(),
                }),
            }
        }
        Self::from_parts(out)
    }

    /// Rebinds every `Hole`, `Param`, and `Field` to `target_var` (used when loading a class-field
    /// `StrExpr` written in another method into the current method's `OP_LOAD_KEY` register).
    pub fn rebind_holes(&self, target_var: u16) -> Self {
        let mut out = Vec::with_capacity(self.parts.len());
        for part in &self.parts {
            match part {
                StrPart::Const(s) => out.push(StrPart::Const(s.clone())),
                StrPart::Hole { .. } | StrPart::Param { .. } | StrPart::Field { .. } => {
                    out.push(StrPart::Hole { var_id: target_var });
                }
            }
        }
        Self::from_parts(out)
    }

    /// Replaces every `Hole { var_id }` equal to `target_var` with `replacement`'s parts,
    /// re-normalizing adjacent `Const` parts and bounds.
    pub fn substitute_var(&self, target_var: u16, replacement: &StrExpr) -> Self {
        let mut out = Vec::with_capacity(self.parts.len() + replacement.parts.len());
        for part in &self.parts {
            match *part {
                StrPart::Hole { var_id } if var_id == target_var => {
                    out.extend(replacement.parts.iter().cloned());
                }
                ref other => out.push(other.clone()),
            }
        }
        Self::from_parts(out)
    }

    /// Reverses an eager same-file field expansion (`expanded`, whose holes were rebound to
    /// `target_var`) or an unresolved `Hole { var_id: target_var }` back into
    /// `StrPart::Field { field_name }` so callers can substitute per-receiver field values.
    pub fn unexpand_field(&self, target_var: u16, expanded: &StrExpr, field_name: &str) -> Self {
        let first_h = expanded
            .parts
            .iter()
            .position(|p| matches!(p, StrPart::Hole { var_id } if *var_id == target_var));
        let last_h = expanded
            .parts
            .iter()
            .rposition(|p| matches!(p, StrPart::Hole { var_id } if *var_id == target_var));
        let (Some(first_h), Some(last_h)) = (first_h, last_h) else {
            return self.substitute_var(target_var, &Self::field(field_name));
        };

        let pre_opt = if first_h == 1 {
            match &expanded.parts[0] {
                StrPart::Const(s) => Some(s.as_str()),
                _ => None,
            }
        } else {
            None
        };
        let middle = &expanded.parts[first_h..=last_h];
        let suf_opt = if last_h + 1 < expanded.parts.len() {
            match &expanded.parts[last_h + 1] {
                StrPart::Const(s) => Some(s.as_str()),
                _ => None,
            }
        } else {
            None
        };

        let mut out: Vec<StrPart> = Vec::with_capacity(self.parts.len());
        let mut i = 0usize;
        while i < self.parts.len() {
            let mid_matches =
                i + middle.len() <= self.parts.len() && self.parts[i..i + middle.len()] == *middle;
            let pre_matches = match pre_opt {
                None => true,
                Some(pre) => {
                    matches!(out.last(), Some(StrPart::Const(prev)) if prev.ends_with(pre))
                }
            };
            let suf_matches = match suf_opt {
                None => true,
                Some(suf) => matches!(
                    self.parts.get(i + middle.len()),
                    Some(StrPart::Const(next)) if next.starts_with(suf)
                ),
            };
            if mid_matches && pre_matches && suf_matches {
                if let Some(pre) = pre_opt
                    && let Some(StrPart::Const(prev)) = out.last_mut()
                {
                    let new_len = prev.len() - pre.len();
                    prev.truncate(new_len);
                    if prev.is_empty() {
                        out.pop();
                    }
                }
                out.push(StrPart::Field {
                    field_name: field_name.to_string(),
                });
                i += middle.len();
                if let Some(suf) = suf_opt
                    && let Some(StrPart::Const(next)) = self.parts.get(i)
                {
                    let rem = &next[suf.len()..];
                    if !rem.is_empty() {
                        out.push(StrPart::Const(rem.to_string()));
                    }
                    i += 1;
                }
            } else {
                out.push(self.parts[i].clone());
                i += 1;
            }
        }
        Self::from_parts(out)
    }

    /// Substitutes each `StrPart::Field { field_name }` using `resolve`, returning the
    /// normalized result and whether at least one field was substituted.
    pub fn substitute_fields<'a, F>(&self, resolve: F) -> (Self, bool)
    where
        F: Fn(&str) -> Option<&'a StrExpr>,
    {
        let mut out = Vec::with_capacity(self.parts.len());
        let mut substituted = false;
        for part in &self.parts {
            match part {
                StrPart::Field { field_name } => {
                    if let Some(rep) = resolve(field_name) {
                        out.extend(rep.parts.iter().cloned());
                        substituted = true;
                    } else {
                        out.push(part.clone());
                    }
                }
                other => out.push(other.clone()),
            }
        }
        (Self::from_parts(out), substituted)
    }

    /// Flattens this symbolic expression into a multi-hole [`MaterializedTemplate`] with
    /// deterministic sentinels `__MAPLE_H0__` .. `__MAPLE_H7__`.
    ///
    /// Reuses the same `hole_id` whenever the same `var_id` appears multiple times.
    /// Returns `None` if there are no `Hole` parts or no non-whitespace `Const` parts.
    pub fn materialize(&self) -> Option<MaterializedTemplate> {
        if !self.has_const() || !self.has_hole() {
            return None;
        }

        let mut template = String::new();
        let mut const_skeleton = String::new();
        let mut hole_vars: Vec<(u8, u16)> = Vec::new();

        for part in &self.parts {
            match part {
                StrPart::Const(s) => {
                    template.push_str(s);
                    const_skeleton.push_str(s);
                }
                StrPart::Hole { var_id } => {
                    if !const_skeleton.is_empty() && !const_skeleton.ends_with(' ') {
                        const_skeleton.push(' ');
                    }
                    let existing = hole_vars
                        .iter()
                        .find(|&&(_, v)| v == *var_id)
                        .map(|&(hid, _)| hid);
                    let hid_opt = match existing {
                        Some(hid) => Some(hid),
                        None if hole_vars.len() < STR_EXPR_MAX_HOLES => {
                            let hid = hole_vars.len() as u8;
                            hole_vars.push((hid, *var_id));
                            Some(hid)
                        }
                        None => None,
                    };
                    if let Some(hid) = hid_opt {
                        template.push_str("__MAPLE_H");
                        template.push((b'0' + hid) as char);
                        template.push_str("__");
                    } else if !template.is_empty() && !template.ends_with(' ') {
                        template.push(' ');
                    }
                }
                StrPart::Param { .. } | StrPart::Field { .. } => {
                    if !const_skeleton.is_empty() && !const_skeleton.ends_with(' ') {
                        const_skeleton.push(' ');
                    }
                }
            }
        }

        if hole_vars.is_empty() {
            return None;
        }

        Some(MaterializedTemplate {
            template,
            const_skeleton,
            hole_vars,
        })
    }
}

/// Truncates `s` to the largest valid UTF-8 prefix whose byte length is `<= max_bytes`.
fn truncate_utf8(s: &str, max_bytes: usize) -> &str {
    if s.len() <= max_bytes {
        return s;
    }
    let mut end = max_bytes;
    while end > 0 && !s.is_char_boundary(end) {
        end -= 1;
    }
    &s[..end]
}
