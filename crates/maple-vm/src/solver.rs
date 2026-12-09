//! Directed Concolic Constraint Solver & Zero-Dependency Regex AST Engine.
//!
//! Two responsibilities — both 100% zero-dependency, deterministic, and bounded:
//! 1. **World Scheduling & Branch Flipping (`WorldPlan`)**:
//!    Maintains consistent per-world assignments for symbolic numeric inputs,
//!    unknown boolean predicates (`if (flag)`), and adversarial string probes,
//!    and flips unexplored branch predicates to drive concolic execution across
//!    correlated control-flow paths.
//! 2. **Real Regex Matcher & Witness Synthesizer (`RegexEngine`)**:
//!    Compiles standard PCRE / POSIX / Python / JS / Java / .NET regular expression
//!    literals into an AST + bounded backtracking matcher so the VM can *literally*
//!    execute `preg_match` / `re.match` / `Regex.IsMatch` / `Pattern.matches` on
//!    concrete probe strings, AND compute the exact set of ASCII characters accepted
//!    by the regex to synthesize regex-satisfying adversarial probes!

use std::collections::{HashMap, HashSet};

use crate::value::NumType;

/// Maximum concrete steps allowed in the zero-dep regex matcher to prevent ReDoS inside the VM.
const MAX_REGEX_STEPS: usize = 4_096;
/// Maximum parenthesis nesting depth in regex parsing to prevent stack-overflow DoS.
const MAX_REGEX_DEPTH: usize = 32;

/// Strategy for seeding symbolic numeric inputs in a concolic world.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum NumericStrategy {
    /// Positive small benign value (`1`).
    Benign,
    /// Upper type boundary (`i32::MAX`, `u32::MAX`, etc.) — witnesses overflow, truncation, OOB, alloc.
    UpperBound,
    /// Lower type boundary (`i32::MIN`, `-1`) — witnesses underflow, negative index/offset.
    LowerBound,
    /// Exact zero (`0`) — witnesses divide/modulo by zero and zero-capacity array indexing.
    Zero,
    /// Moderate positive value (`100`) — witnesses fixed-buffer OOB when `cap < 100`.
    MediumPos,
}

impl NumericStrategy {
    #[inline]
    pub fn seed_int(self, ty: NumType) -> i128 {
        let (lo, hi) = ty.bounds();
        match self {
            Self::Benign => 1,
            Self::UpperBound => match ty {
                NumType::F32 => 1_000_000_000_000,
                NumType::F64 => 1_000_000_000_000_000,
                _ => hi,
            },
            Self::LowerBound => {
                if ty.is_signed() {
                    lo
                } else {
                    0
                }
            }
            Self::Zero => 0,
            Self::MediumPos => 100.min(hi),
        }
    }

    #[inline]
    pub fn seed_float(self) -> f64 {
        match self {
            Self::Benign => 1.5,
            Self::UpperBound => 1e30,
            Self::LowerBound => -1e30,
            Self::Zero => 0.0,
            Self::MediumPos => 100.0,
        }
    }

    #[inline]
    pub const fn label(self) -> &'static str {
        match self {
            Self::Benign => "benign",
            Self::UpperBound => "max",
            Self::LowerBound => "min",
            Self::Zero => "zero",
            Self::MediumPos => "medium",
        }
    }
}

/// Complete concrete input assignment for one concolic execution world.
#[derive(Clone, Debug)]
pub struct WorldPlan {
    /// Concrete strategy for newly created symbolic numeric inputs.
    pub numeric: NumericStrategy,
    /// Explicit per-input concrete integer overrides synthesized by branch flipping.
    pub int_overrides: HashMap<u32, i128>,
    /// Explicit per-input concrete string overrides synthesized by string-equality branch flipping
    /// (allows multi-input witnesses like `mode = "admin"` while `id = "' OR 1=1--"`!).
    pub str_overrides: HashMap<u32, String>,
    /// Named integer overrides synthesized by WP/SMT witness generation (keyed by param/source label).
    pub int_name_overrides: HashMap<String, i128>,
    /// Named string overrides synthesized by WP/SMT witness generation (keyed by param/source label).
    pub str_name_overrides: HashMap<String, String>,
    /// Consistent truth assignment for unknown symbolic branch predicates (keyed by canonical expr).
    pub branch_truths: HashMap<String, bool>,
    /// Default truth value for unseen unknown branch predicates in this world.
    pub default_unknown_branch: bool,
    /// Concrete probe string for external string inputs (`"mapleok"` in benign run,
    /// or grammar-targeted attack probe in differential runs).
    pub string_probe: String,
    /// Whether this run is the benign baseline run for Differential Noninterference.
    pub is_benign_run: bool,
    /// Label describing this probe for concrete witness reporting.
    pub probe_label: String,
}

impl WorldPlan {
    pub fn benign() -> Self {
        Self {
            numeric: NumericStrategy::Benign,
            int_overrides: HashMap::new(),
            str_overrides: HashMap::new(),
            int_name_overrides: HashMap::new(),
            str_name_overrides: HashMap::new(),
            branch_truths: HashMap::new(),
            default_unknown_branch: true,
            string_probe: "mapleok".to_string(),
            is_benign_run: true,
            probe_label: "benign".to_string(),
        }
    }

    pub fn numeric_world(numeric: NumericStrategy, default_unknown_branch: bool) -> Self {
        Self {
            numeric,
            int_overrides: HashMap::new(),
            str_overrides: HashMap::new(),
            int_name_overrides: HashMap::new(),
            str_name_overrides: HashMap::new(),
            branch_truths: HashMap::new(),
            default_unknown_branch,
            string_probe: numeric.seed_int(NumType::I32).to_string(),
            is_benign_run: false,
            probe_label: format!("{}(branch={default_unknown_branch})", numeric.label()),
        }
    }

    pub fn attack_probe(
        label: impl Into<String>,
        probe: impl Into<String>,
        default_unknown_branch: bool,
    ) -> Self {
        Self {
            numeric: NumericStrategy::Benign,
            int_overrides: HashMap::new(),
            str_overrides: HashMap::new(),
            int_name_overrides: HashMap::new(),
            str_name_overrides: HashMap::new(),
            branch_truths: HashMap::new(),
            default_unknown_branch,
            string_probe: probe.into(),
            is_benign_run: false,
            probe_label: label.into(),
        }
    }
}

/// Recorded symbolic branch event for directed concolic branch flipping.
#[derive(Clone, Debug)]
pub enum ObservedBranch {
    /// An unknown boolean expression `expr_key` took `taken` (`true`/`false`).
    UnknownPred { expr_key: String, taken: bool },
    /// A numeric comparison `sym_id <op> rhs` took `taken`.
    NumericCmp {
        sym_id: u32,
        ty: NumType,
        /// Concrete value that would flip this branch to the opposite side.
        flip_value: i128,
    },
    /// A regex guard rejected the current string probe, with the exact charset permitted by the regex.
    RegexGuard {
        pattern: String,
        anchored: bool,
        accepted_ascii: [bool; 128],
    },
    /// A structural string validator (`FILTER_VALIDATE_EMAIL`, `FILTER_VALIDATE_URL`,
    /// `startsWith`, `endsWith`, `contains`) rejected the current probe; carries
    /// synthesized validator-satisfying benign & adversarial probes.
    ValidatorGuard {
        label: String,
        benign_probe: String,
        attack_probe: String,
    },
    /// A string-equality guard (`sym_str == "admin"` or `sym_str.equals("delete")`) evaluated
    /// `false`; overrides ONLY `sym_id` to `target` while preserving adversarial probes on other inputs!
    StringEq { sym_id: u32, target: String },
}

/// Synthesizes a benign concrete probe string satisfying `accepted_ascii`
/// (e.g., `"12345"` when a regex only accepts digits, `"mapleok"` when letters are allowed).
pub fn synthesize_benign_for_charset(accepted: &[bool; 128]) -> String {
    let letters = "mapleok";
    if letters.bytes().all(|b| accepted[b as usize]) {
        return letters.to_string();
    }
    if (b'0'..=b'9').all(|b| accepted[b as usize]) {
        return "12345".to_string();
    }
    let mut out = String::new();
    for b in b'a'..=b'z' {
        if accepted[b as usize] {
            out.push(b as char);
            if out.len() >= 4 {
                break;
            }
        }
    }
    if out.is_empty() {
        for b in b'0'..=b'9' {
            if accepted[b as usize] {
                out.push(b as char);
                if out.len() >= 4 {
                    break;
                }
            }
        }
    }
    if out.is_empty() { "a".to_string() } else { out }
}

/// Synthesizes a compact adversarial probe string that satisfies `accepted_ascii`
/// (preserving every dangerous metacharacter permitted by a regex guard!).
pub fn synthesize_probe_for_charset(accepted: &[bool; 128]) -> String {
    let mut out = String::from("a");
    // Priority-ordered metacharacters across SQL, HTML, CSS, JS, XPath, LDAP, Shell, HTTP, URL, Path, Printf
    let metas: &[u8] = b"'\"<>;&|$`()*\\/:\r\n%{}[]=.?";
    for &b in metas {
        if (b as usize) < 128 && accepted[b as usize] {
            out.push(b as char);
        }
    }
    if out.len() == 1 {
        // Only alphanumeric / safe chars allowed — synthesize a benign token
        for b in b'0'..=b'9' {
            if accepted[b as usize] {
                out.push(b as char);
                break;
            }
        }
    } else {
        out.push('b');
    }
    out
}

/// Deduplicates candidate flipped worlds before adding them to the concolic worklist.
pub fn enqueue_flipped_worlds(
    base: &WorldPlan,
    observed: &[ObservedBranch],
    seen: &mut HashSet<String>,
    queue: &mut Vec<WorldPlan>,
    max_worlds: usize,
) {
    for ev in observed {
        if queue.len() >= max_worlds {
            break;
        }
        match ev {
            ObservedBranch::UnknownPred { expr_key, taken } => {
                let mut next = base.clone();
                next.branch_truths.insert(expr_key.clone(), !*taken);
                let sig = format!("u:{}:{}={}", next.probe_label, expr_key, !*taken);
                if seen.insert(sig) {
                    queue.push(next);
                }
            }
            ObservedBranch::NumericCmp {
                sym_id,
                ty,
                flip_value,
            } => {
                let (lo, hi) = ty.bounds();
                if *flip_value < lo || *flip_value > hi {
                    continue;
                }
                let mut next = base.clone();
                next.int_overrides.insert(*sym_id, *flip_value);
                next.probe_label = format!("sym{sym_id}={flip_value}");
                let sig = format!("n:{sym_id}={flip_value}");
                if seen.insert(sig) {
                    queue.push(next);
                }
            }
            ObservedBranch::RegexGuard {
                pattern,
                accepted_ascii,
                ..
            } => {
                let probe = if base.is_benign_run {
                    synthesize_benign_for_charset(accepted_ascii)
                } else {
                    synthesize_probe_for_charset(accepted_ascii)
                };
                if probe != base.string_probe {
                    let sig = format!("r:{}:{pattern}:{probe}", base.is_benign_run);
                    if seen.insert(sig) {
                        let mut next = base.clone();
                        next.string_probe = probe;
                        next.probe_label = format!("regex-adapted({pattern})");
                        queue.push(next);
                    }
                }
            }
            ObservedBranch::ValidatorGuard {
                label,
                benign_probe,
                attack_probe,
            } => {
                let probe = if base.is_benign_run {
                    benign_probe.clone()
                } else {
                    attack_probe.clone()
                };
                if probe != base.string_probe {
                    let sig = format!("v:{}:{label}:{probe}", base.is_benign_run);
                    if seen.insert(sig) {
                        let mut next = base.clone();
                        next.string_probe = probe;
                        next.probe_label = format!("validator({label})");
                        queue.push(next);
                    }
                }
            }
            ObservedBranch::StringEq { sym_id, target } => {
                if base.str_overrides.get(sym_id).map(String::as_str) != Some(target.as_str()) {
                    let sig = format!(
                        "se:{}:{}:{sym_id}={target}",
                        base.is_benign_run, base.probe_label
                    );
                    if seen.insert(sig) {
                        let mut next = base.clone();
                        next.str_overrides.insert(*sym_id, target.clone());
                        next.probe_label = format!("sym{sym_id}='{target}'");
                        queue.push(next);
                    }
                }
            }
        }
    }
}

// =============================================================================
// Zero-Dependency Regex Parser, Matcher & Character-Set Analyzer
// =============================================================================

#[derive(Clone, Debug)]
enum RxNode {
    Empty,
    AnchorStart,
    AnchorEnd,
    Class([bool; 128]),
    Seq(Vec<RxNode>),
    Alt(Vec<RxNode>),
    Repeat {
        inner: Box<RxNode>,
        min: usize,
        max: Option<usize>,
    },
}

/// Compiled zero-dependency regex supporting standard PCRE / POSIX / Python / JS / Java / .NET syntax.
#[derive(Clone, Debug)]
pub struct CompiledRegex {
    root: RxNode,
    case_insensitive: bool,
    dot_all: bool,
    pub anchored_full: bool,
    pub accepted_ascii: [bool; 128],
}

impl CompiledRegex {
    /// Parses a regex pattern (optionally wrapped in PHP/JS `/pattern/flags` delimiters).
    pub fn compile(raw: &str, force_full_match: bool) -> Option<Self> {
        let (pat, flags) = strip_delimiters(raw);
        let case_insensitive = flags.contains('i');
        let dot_all = flags.contains('s');
        let bytes = pat.as_bytes();
        let mut pos = 0usize;
        let root = parse_alt(bytes, &mut pos, case_insensitive, dot_all, 0)?;
        let anchored_full = force_full_match || is_fully_anchored(&root);
        let mut accepted_ascii = [false; 128];
        if anchored_full {
            collect_accepted(&root, &mut accepted_ascii);
        } else {
            // Unanchored regex can match a substring anywhere -> arbitrary chars permitted outside match!
            accepted_ascii = [true; 128];
        }
        Some(Self {
            root,
            case_insensitive,
            dot_all,
            anchored_full,
            accepted_ascii,
        })
    }

    /// Executes the regex against concrete `input` (with strict step budget).
    pub fn is_match(&self, input: &str, require_full: bool) -> bool {
        let bytes = input.as_bytes();
        let mut steps = 0usize;
        if require_full {
            let mut ends = Vec::new();
            match_node(&self.root, bytes, 0, &mut ends, &mut steps);
            return ends.contains(&bytes.len());
        }
        // Search starting at each byte offset (capped for safety)
        let max_start = bytes.len().min(256);
        for start in 0..=max_start {
            let mut ends = Vec::new();
            match_node(&self.root, bytes, start, &mut ends, &mut steps);
            if !ends.is_empty() {
                return true;
            }
            if steps >= MAX_REGEX_STEPS {
                break;
            }
        }
        false
    }

    /// Replaces all non-overlapping matches of `self` in `input` with `replacement`.
    pub fn replace_all(&self, input: &str, replacement: &str) -> String {
        let bytes = input.as_bytes();
        let mut out = String::with_capacity(input.len());
        let mut pos = 0usize;
        let mut steps = 0usize;
        while pos <= bytes.len() && steps < MAX_REGEX_STEPS {
            let mut ends = Vec::new();
            match_node(&self.root, bytes, pos, &mut ends, &mut steps);
            // Pick longest match at `pos`
            if let Some(&end) = ends.iter().max()
                && end > pos
                && input.is_char_boundary(end)
            {
                out.push_str(replacement);
                pos = end;
                continue;
            }
            if pos < bytes.len() {
                if input.is_char_boundary(pos) {
                    let ch = input[pos..].chars().next().unwrap_or('\0');
                    out.push(ch);
                    pos += ch.len_utf8();
                } else {
                    pos += 1;
                }
            } else {
                break;
            }
        }
        if pos < bytes.len() && input.is_char_boundary(pos) {
            out.push_str(&input[pos..]);
        }
        out
    }

    #[inline]
    pub fn case_insensitive(&self) -> bool {
        self.case_insensitive
    }

    #[inline]
    pub fn dot_all(&self) -> bool {
        self.dot_all
    }
}

fn strip_delimiters(raw: &str) -> (&str, &str) {
    let s = raw.trim();
    if s.len() >= 2 {
        let first = s.as_bytes()[0];
        if matches!(first, b'/' | b'#' | b'~' | b'%' | b'@')
            && let Some(last_idx) = s[1..].rfind(first as char)
        {
            let end = last_idx + 1;
            let flags = &s[end + 1..];
            if flags.bytes().all(|b| b.is_ascii_alphabetic()) {
                return (&s[1..end], flags);
            }
        }
    }
    (s, "")
}

fn is_fully_anchored(node: &RxNode) -> bool {
    match node {
        RxNode::Seq(items) => {
            let has_start = items
                .first()
                .is_some_and(|n| matches!(n, RxNode::AnchorStart));
            let has_end = items.last().is_some_and(|n| matches!(n, RxNode::AnchorEnd));
            has_start && has_end
        }
        RxNode::Alt(branches) => !branches.is_empty() && branches.iter().all(is_fully_anchored),
        _ => false,
    }
}

fn collect_accepted(node: &RxNode, out: &mut [bool; 128]) {
    match node {
        RxNode::Empty | RxNode::AnchorStart | RxNode::AnchorEnd => {}
        RxNode::Class(mask) => {
            for (dst, &src) in out.iter_mut().zip(mask.iter()) {
                *dst |= src;
            }
        }
        RxNode::Seq(items) | RxNode::Alt(items) => {
            for item in items {
                collect_accepted(item, out);
            }
        }
        RxNode::Repeat { inner, .. } => collect_accepted(inner, out),
    }
}

fn parse_alt(
    bytes: &[u8],
    pos: &mut usize,
    ci: bool,
    dot_all: bool,
    depth: usize,
) -> Option<RxNode> {
    if depth >= MAX_REGEX_DEPTH {
        return None;
    }
    let mut branches = Vec::new();
    branches.push(parse_seq(bytes, pos, ci, dot_all, depth + 1)?);
    while *pos < bytes.len() && bytes[*pos] == b'|' {
        *pos += 1;
        branches.push(parse_seq(bytes, pos, ci, dot_all, depth + 1)?);
    }
    if branches.len() == 1 {
        Some(branches.pop().unwrap())
    } else {
        Some(RxNode::Alt(branches))
    }
}

fn parse_seq(
    bytes: &[u8],
    pos: &mut usize,
    ci: bool,
    dot_all: bool,
    depth: usize,
) -> Option<RxNode> {
    if depth >= MAX_REGEX_DEPTH {
        return None;
    }
    let mut items = Vec::new();
    while *pos < bytes.len() && bytes[*pos] != b'|' && bytes[*pos] != b')' {
        let mut atom = parse_atom(bytes, pos, ci, dot_all, depth + 1)?;
        // Parse optional quantifier
        if *pos < bytes.len() {
            match bytes[*pos] {
                b'*' => {
                    *pos += 1;
                    if *pos < bytes.len() && bytes[*pos] == b'?' {
                        *pos += 1;
                    }
                    atom = RxNode::Repeat {
                        inner: Box::new(atom),
                        min: 0,
                        max: None,
                    };
                }
                b'+' => {
                    *pos += 1;
                    if *pos < bytes.len() && bytes[*pos] == b'?' {
                        *pos += 1;
                    }
                    atom = RxNode::Repeat {
                        inner: Box::new(atom),
                        min: 1,
                        max: None,
                    };
                }
                b'?' => {
                    *pos += 1;
                    if *pos < bytes.len() && bytes[*pos] == b'?' {
                        *pos += 1;
                    }
                    atom = RxNode::Repeat {
                        inner: Box::new(atom),
                        min: 0,
                        max: Some(1),
                    };
                }
                b'{' => {
                    if let Some((min, max, next_pos)) = parse_brace_quant(bytes, *pos) {
                        *pos = next_pos;
                        if *pos < bytes.len() && bytes[*pos] == b'?' {
                            *pos += 1;
                        }
                        atom = RxNode::Repeat {
                            inner: Box::new(atom),
                            min,
                            max,
                        };
                    }
                }
                _ => {}
            }
        }
        items.push(atom);
    }
    if items.is_empty() {
        Some(RxNode::Empty)
    } else if items.len() == 1 {
        Some(items.pop().unwrap())
    } else {
        Some(RxNode::Seq(items))
    }
}

fn parse_brace_quant(bytes: &[u8], start: usize) -> Option<(usize, Option<usize>, usize)> {
    let mut i = start + 1;
    let mut min = 0usize;
    let mut has_min = false;
    while i < bytes.len() && bytes[i].is_ascii_digit() {
        min = min
            .saturating_mul(10)
            .saturating_add((bytes[i] - b'0') as usize);
        has_min = true;
        i += 1;
    }
    if !has_min || i >= bytes.len() {
        return None;
    }
    if bytes[i] == b'}' {
        return Some((min.min(64), Some(min.min(64)), i + 1));
    }
    if bytes[i] != b',' {
        return None;
    }
    i += 1;
    if i < bytes.len() && bytes[i] == b'}' {
        return Some((min.min(64), None, i + 1));
    }
    let mut max = 0usize;
    let mut has_max = false;
    while i < bytes.len() && bytes[i].is_ascii_digit() {
        max = max
            .saturating_mul(10)
            .saturating_add((bytes[i] - b'0') as usize);
        has_max = true;
        i += 1;
    }
    if has_max && i < bytes.len() && bytes[i] == b'}' {
        Some((min.min(64), Some(max.min(64)), i + 1))
    } else {
        None
    }
}

fn parse_atom(
    bytes: &[u8],
    pos: &mut usize,
    ci: bool,
    dot_all: bool,
    depth: usize,
) -> Option<RxNode> {
    if depth >= MAX_REGEX_DEPTH || *pos >= bytes.len() {
        return None;
    }
    match bytes[*pos] {
        b'^' => {
            *pos += 1;
            Some(RxNode::AnchorStart)
        }
        b'$' => {
            *pos += 1;
            Some(RxNode::AnchorEnd)
        }
        b'.' => {
            *pos += 1;
            let mut mask = [true; 128];
            if !dot_all {
                mask[b'\n' as usize] = false;
            }
            Some(RxNode::Class(mask))
        }
        b'(' => {
            *pos += 1;
            // Skip non-capturing `(?:` or inline flag prefixes like `(?i:`
            if *pos + 1 < bytes.len() && bytes[*pos] == b'?' {
                *pos += 1;
                while *pos < bytes.len() && bytes[*pos] != b':' && bytes[*pos] != b')' {
                    *pos += 1;
                }
                if *pos < bytes.len() && bytes[*pos] == b':' {
                    *pos += 1;
                }
            }
            let inner = parse_alt(bytes, pos, ci, dot_all, depth + 1)?;
            if *pos < bytes.len() && bytes[*pos] == b')' {
                *pos += 1;
            }
            Some(inner)
        }
        b'[' => parse_char_class(bytes, pos, ci),
        b'\\' => {
            *pos += 1;
            if *pos >= bytes.len() {
                return None;
            }
            let esc = bytes[*pos];
            *pos += 1;
            match esc {
                b'A' => Some(RxNode::AnchorStart),
                b'z' | b'Z' => Some(RxNode::AnchorEnd),
                b'b' | b'B' => Some(RxNode::Empty),
                _ => {
                    let mut mask = [false; 128];
                    add_escape_class(esc, &mut mask, ci);
                    Some(RxNode::Class(mask))
                }
            }
        }
        ch => {
            *pos += 1;
            let mut mask = [false; 128];
            set_char(&mut mask, ch, ci);
            Some(RxNode::Class(mask))
        }
    }
}

fn parse_char_class(bytes: &[u8], pos: &mut usize, ci: bool) -> Option<RxNode> {
    *pos += 1; // skip '['
    let negated = *pos < bytes.len() && bytes[*pos] == b'^';
    if negated {
        *pos += 1;
    }
    let mut mask = [false; 128];
    let mut first = true;
    while *pos < bytes.len() && (first || bytes[*pos] != b']') {
        first = false;
        if bytes[*pos] == b'\\' && *pos + 1 < bytes.len() {
            *pos += 1;
            let esc = bytes[*pos];
            *pos += 1;
            add_escape_class(esc, &mut mask, ci);
            continue;
        }
        let start_ch = bytes[*pos];
        *pos += 1;
        if *pos + 1 < bytes.len() && bytes[*pos] == b'-' && bytes[*pos + 1] != b']' {
            *pos += 1; // skip '-'
            let end_ch = if bytes[*pos] == b'\\' && *pos + 1 < bytes.len() {
                *pos += 1;
                let e = bytes[*pos];
                *pos += 1;
                unescape_single(e)
            } else {
                let e = bytes[*pos];
                *pos += 1;
                e
            };
            let lo = start_ch.min(end_ch);
            let hi = start_ch.max(end_ch).min(127);
            for b in lo..=hi {
                set_char(&mut mask, b, ci);
            }
        } else {
            set_char(&mut mask, start_ch, ci);
        }
    }
    if *pos < bytes.len() && bytes[*pos] == b']' {
        *pos += 1;
    }
    if negated {
        for slot in &mut mask {
            *slot = !*slot;
        }
    }
    Some(RxNode::Class(mask))
}

fn set_char(mask: &mut [bool; 128], b: u8, ci: bool) {
    if (b as usize) < 128 {
        mask[b as usize] = true;
        if ci {
            if b.is_ascii_lowercase() {
                mask[b.to_ascii_uppercase() as usize] = true;
            } else if b.is_ascii_uppercase() {
                mask[b.to_ascii_lowercase() as usize] = true;
            }
        }
    }
}

fn unescape_single(esc: u8) -> u8 {
    match esc {
        b'n' => b'\n',
        b'r' => b'\r',
        b't' => b'\t',
        b'0' => 0,
        other => other,
    }
}

fn add_escape_class(esc: u8, mask: &mut [bool; 128], ci: bool) {
    match esc {
        b'd' => {
            for b in b'0'..=b'9' {
                mask[b as usize] = true;
            }
        }
        b'D' => {
            for b in 0u8..128 {
                if !b.is_ascii_digit() {
                    mask[b as usize] = true;
                }
            }
        }
        b'w' => {
            for b in 0u8..128 {
                if b.is_ascii_alphanumeric() || b == b'_' {
                    mask[b as usize] = true;
                }
            }
        }
        b'W' => {
            for b in 0u8..128 {
                if !(b.is_ascii_alphanumeric() || b == b'_') {
                    mask[b as usize] = true;
                }
            }
        }
        b's' => {
            for b in [b' ', b'\t', b'\n', b'\r', 0x0b, 0x0c] {
                mask[b as usize] = true;
            }
        }
        b'S' => {
            for b in 0u8..128 {
                if !matches!(b, b' ' | b'\t' | b'\n' | b'\r' | 0x0b | 0x0c) {
                    mask[b as usize] = true;
                }
            }
        }
        other => set_char(mask, unescape_single(other), ci),
    }
}

fn match_node(
    node: &RxNode,
    input: &[u8],
    pos: usize,
    out_ends: &mut Vec<usize>,
    steps: &mut usize,
) {
    *steps += 1;
    if *steps >= MAX_REGEX_STEPS {
        return;
    }
    match node {
        RxNode::Empty => push_unique(out_ends, pos),
        RxNode::AnchorStart => {
            if pos == 0 {
                push_unique(out_ends, pos);
            }
        }
        RxNode::AnchorEnd => {
            if pos == input.len() {
                push_unique(out_ends, pos);
            }
        }
        RxNode::Class(mask) => {
            if pos < input.len() {
                let b = input[pos];
                if b < 128 && mask[b as usize] {
                    push_unique(out_ends, pos + 1);
                } else if b >= 128 {
                    // Advance by the FULL UTF-8 scalar width so `pos` ALWAYS stays on a valid char boundary!
                    // Only match non-ASCII bytes on broad character classes (`.`, `\w`, negated `[^...]`),
                    // NEVER on narrow single-letter literals like `/^a/`.
                    if mask[b'a' as usize] && mask[b'z' as usize] && mask[b'0' as usize] {
                        let width = utf8_lead_len(b);
                        let next_pos = (pos + width).min(input.len());
                        push_unique(out_ends, next_pos);
                    }
                }
            }
        }
        RxNode::Seq(items) => {
            let mut cur = vec![pos];
            for item in items {
                let mut next = Vec::new();
                for &p in &cur {
                    match_node(item, input, p, &mut next, steps);
                    if *steps >= MAX_REGEX_STEPS {
                        break;
                    }
                }
                cur = next;
                if cur.is_empty() {
                    return;
                }
            }
            for p in cur {
                push_unique(out_ends, p);
            }
        }
        RxNode::Alt(branches) => {
            for b in branches {
                match_node(b, input, pos, out_ends, steps);
                if *steps >= MAX_REGEX_STEPS {
                    break;
                }
            }
        }
        RxNode::Repeat { inner, min, max } => {
            let limit = max.unwrap_or(input.len().saturating_sub(pos) + 1).min(128);
            let mut cur = vec![pos];
            if *min == 0 {
                push_unique(out_ends, pos);
            }
            for rep in 1..=limit {
                let mut next = Vec::new();
                for &p in &cur {
                    match_node(inner, input, p, &mut next, steps);
                    if *steps >= MAX_REGEX_STEPS {
                        break;
                    }
                }
                // Guard against empty-match infinite repetition
                next.retain(|&np| !cur.contains(&np));
                if next.is_empty() {
                    break;
                }
                if rep >= *min {
                    for &p in &next {
                        push_unique(out_ends, p);
                    }
                }
                cur = next;
            }
        }
    }
}

#[inline]
fn push_unique(v: &mut Vec<usize>, pos: usize) {
    if !v.contains(&pos) && v.len() < 64 {
        v.push(pos);
    }
}

/// Returns the UTF-8 byte length for a leading byte `b` (per RFC 3629),
/// guaranteeing regex matching never splits a multi-byte scalar value.
#[inline]
const fn utf8_lead_len(b: u8) -> usize {
    if b < 0x80 {
        1
    } else if b & 0xE0 == 0xC0 {
        2
    } else if b & 0xF0 == 0xE0 {
        3
    } else if b & 0xF8 == 0xF0 {
        4
    } else {
        1
    }
}
