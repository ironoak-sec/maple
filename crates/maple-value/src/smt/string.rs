//! String + Length equivalence class closure and constructive witness synthesis.

use std::collections::{BTreeSet, HashSet};

use super::types::SmtVar;

/// Maximum concrete string length allocated during witness synthesis (prevents OOM DoS).
pub(super) const MAX_SYNTH_STR_LEN: usize = 4_096;
/// Maximum perturbation attempts when avoiding `StrNe` / `StrVarNe` collisions.
const MAX_STR_PERTURB_TRIES: usize = 32;

pub(super) struct StrClassInfo {
    pub(super) rep_var: SmtVar,
    pub(super) members: Vec<SmtVar>,
    pub(super) eq_val: Option<String>,
    pub(super) ne_vals: BTreeSet<String>,
    pub(super) prefixes: Vec<String>,
    pub(super) suffixes: Vec<String>,
    pub(super) contains: Vec<String>,
    pub(super) has_charset: bool,
    pub(super) charset: [bool; 128],
    pub(super) allowed_bytes: Vec<u8>,
    max_prefix: String,
    max_suffix: String,
    pub(super) min_len: usize,
    pub(super) preferred_len: usize,
}

impl StrClassInfo {
    pub(super) fn new(rep_var: SmtVar) -> Self {
        Self {
            rep_var,
            members: Vec::new(),
            eq_val: None,
            ne_vals: BTreeSet::new(),
            prefixes: Vec::new(),
            suffixes: Vec::new(),
            contains: Vec::new(),
            has_charset: false,
            charset: [true; 128],
            allowed_bytes: Vec::new(),
            max_prefix: String::new(),
            max_suffix: String::new(),
            min_len: 0,
            preferred_len: 0,
        }
    }

    fn check_charset_str(&self, s: &str) -> bool {
        if !self.has_charset {
            return true;
        }
        s.bytes()
            .all(|b| (b as usize) < 128 && self.charset[b as usize])
    }

    pub(super) fn analyze_and_tighten(&mut self) -> Result<(), String> {
        // Compute ordered preferred printable bytes inside the allowed charset.
        if self.has_charset {
            for &preferred in b"ab0123456789cdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_-" {
                if self.charset[preferred as usize] && !self.allowed_bytes.contains(&preferred) {
                    self.allowed_bytes.push(preferred);
                }
            }
            for b in 0u8..128 {
                if self.charset[b as usize] && !self.allowed_bytes.contains(&b) {
                    self.allowed_bytes.push(b);
                }
            }
        } else {
            self.allowed_bytes = b"ab0123456789xyz_".to_vec();
        }

        // Longest prefix compatibility.
        if let Some(longest) = self.prefixes.iter().max_by_key(|p| p.len()) {
            self.max_prefix = longest.clone();
            for p in &self.prefixes {
                if !self.max_prefix.starts_with(p.as_str()) {
                    return Err(format!(
                        "incompatible prefixes {:?} and {:?} on `{}`",
                        p, self.max_prefix, self.rep_var.0
                    ));
                }
            }
        }

        // Longest suffix compatibility.
        if let Some(longest) = self.suffixes.iter().max_by_key(|s| s.len()) {
            self.max_suffix = longest.clone();
            for sf in &self.suffixes {
                if !self.max_suffix.ends_with(sf.as_str()) {
                    return Err(format!(
                        "incompatible suffixes {:?} and {:?} on `{}`",
                        sf, self.max_suffix, self.rep_var.0
                    ));
                }
            }
        }

        // Charset validation against required literals.
        if !self.check_charset_str(&self.max_prefix) {
            return Err(format!(
                "prefix {:?} violates charset on `{}`",
                self.max_prefix, self.rep_var.0
            ));
        }
        if !self.check_charset_str(&self.max_suffix) {
            return Err(format!(
                "suffix {:?} violates charset on `{}`",
                self.max_suffix, self.rep_var.0
            ));
        }
        for c in &self.contains {
            if !self.check_charset_str(c) {
                return Err(format!(
                    "contains {:?} violates charset on `{}`",
                    c, self.rep_var.0
                ));
            }
        }

        // Exact StrEq validation.
        if let Some(s) = &self.eq_val {
            if self.ne_vals.contains(s) {
                return Err(format!(
                    "string equality/disequality contradiction on `{}` for {:?}",
                    self.rep_var.0, s
                ));
            }
            if !s.starts_with(self.max_prefix.as_str()) {
                return Err(format!(
                    "string {:?} does not satisfy prefix {:?} on `{}`",
                    s, self.max_prefix, self.rep_var.0
                ));
            }
            if !s.ends_with(self.max_suffix.as_str()) {
                return Err(format!(
                    "string {:?} does not satisfy suffix {:?} on `{}`",
                    s, self.max_suffix, self.rep_var.0
                ));
            }
            for c in &self.contains {
                if !s.contains(c.as_str()) {
                    return Err(format!(
                        "string {:?} does not contain {:?} on `{}`",
                        s, c, self.rep_var.0
                    ));
                }
            }
            if !self.check_charset_str(s) {
                return Err(format!(
                    "string {:?} violates charset on `{}`",
                    s, self.rep_var.0
                ));
            }
            self.min_len = s.len();
            self.preferred_len = s.len();
            return Ok(());
        }

        // Sound minimum length lower bound.
        let ov = max_suffix_prefix_overlap(&self.max_prefix, &self.max_suffix);
        let ps_min = self
            .max_prefix
            .len()
            .saturating_add(self.max_suffix.len())
            .saturating_sub(ov);
        let mut min_len = ps_min;
        for c in &self.contains {
            min_len = min_len.max(c.len());
        }
        if min_len == 0 && self.ne_vals.contains("") {
            min_len = 1;
        }
        self.min_len = min_len;

        // Compute a comfortable synthesis length that fits prefix + missing contains + suffix.
        let mut extra_contains = 0usize;
        for c in &self.contains {
            if !self.max_prefix.contains(c.as_str()) && !self.max_suffix.contains(c.as_str()) {
                extra_contains = extra_contains.saturating_add(c.len());
            }
        }
        let non_overlap = self
            .max_prefix
            .len()
            .saturating_add(extra_contains)
            .saturating_add(self.max_suffix.len());
        self.preferred_len = min_len.max(non_overlap).min(MAX_SYNTH_STR_LEN);
        Ok(())
    }

    /// Exact combinatorial check when LIA uniquely fixes `len(var) == fixed_len`.
    pub(super) fn check_fixed_length(&self, fixed_len: i128) -> Result<(), String> {
        if fixed_len < 0 {
            return Err(format!(
                "negative string length {fixed_len} on `{}`",
                self.rep_var.0
            ));
        }
        let Ok(len) = usize::try_from(fixed_len) else {
            return Ok(());
        };
        if len < self.min_len {
            return Err(format!(
                "string length {len} below minimum required {} on `{}`",
                self.min_len, self.rep_var.0
            ));
        }

        // If `len <= |prefix| + |suffix|`, every byte of the string is uniquely forced!
        let p_len = self.max_prefix.len();
        let s_len = self.max_suffix.len();
        if len <= p_len.saturating_add(s_len) && len <= MAX_SYNTH_STR_LEN {
            let ov = p_len + s_len - len;
            let p_bytes = self.max_prefix.as_bytes();
            let s_bytes = self.max_suffix.as_bytes();
            if p_bytes[p_len - ov..] != s_bytes[..ov] {
                return Err(format!(
                    "prefix {:?} and suffix {:?} cannot overlap to length {len} on `{}`",
                    self.max_prefix, self.max_suffix, self.rep_var.0
                ));
            }
            if !self.max_suffix.is_char_boundary(ov) {
                return Err(format!(
                    "UTF-8 boundary mismatch for length {len} on `{}`",
                    self.rep_var.0
                ));
            }
            let mut forced = String::with_capacity(len);
            forced.push_str(&self.max_prefix);
            forced.push_str(&self.max_suffix[ov..]);
            return self.validate_unique_candidate(&forced);
        }

        // If charset has exactly 1 allowed character and `len` is bounded, only one string exists.
        if self.has_charset && self.allowed_bytes.len() == 1 && len <= MAX_SYNTH_STR_LEN {
            let ch = self.allowed_bytes[0] as char;
            let forced: String = std::iter::repeat_n(ch, len).collect();
            return self.validate_unique_candidate(&forced);
        }

        Ok(())
    }

    fn validate_unique_candidate(&self, s: &str) -> Result<(), String> {
        if self.ne_vals.contains(s) {
            return Err(format!(
                "unique forced string {:?} violates StrNe on `{}`",
                s, self.rep_var.0
            ));
        }
        if !s.starts_with(self.max_prefix.as_str()) {
            return Err(format!(
                "unique forced string {:?} violates prefix {:?} on `{}`",
                s, self.max_prefix, self.rep_var.0
            ));
        }
        if !s.ends_with(self.max_suffix.as_str()) {
            return Err(format!(
                "unique forced string {:?} violates suffix {:?} on `{}`",
                s, self.max_suffix, self.rep_var.0
            ));
        }
        for c in &self.contains {
            if !s.contains(c.as_str()) {
                return Err(format!(
                    "unique forced string {:?} does not contain {:?} on `{}`",
                    s, c, self.rep_var.0
                ));
            }
        }
        if !self.check_charset_str(s) {
            return Err(format!(
                "unique forced string {:?} violates charset on `{}`",
                s, self.rep_var.0
            ));
        }
        Ok(())
    }

    /// Synthesizes a concrete string of exact byte length `target_len` avoiding `forbidden`.
    pub(super) fn synthesize(
        &self,
        target_len: usize,
        forbidden: &HashSet<&str>,
    ) -> Option<String> {
        if target_len > MAX_SYNTH_STR_LEN {
            return None;
        }
        if let Some(s) = &self.eq_val {
            return (s.len() == target_len && !forbidden.contains(s.as_str())).then(|| s.clone());
        }

        let p = &self.max_prefix;
        let sf = &self.max_suffix;
        if target_len < p.len() || target_len < sf.len() {
            return None;
        }

        // Case A: prefix and suffix touch or overlap (`target_len <= |p| + |sf|`).
        if target_len <= p.len().saturating_add(sf.len()) {
            let ov = p.len() + sf.len() - target_len;
            if p.as_bytes()[p.len() - ov..] != sf.as_bytes()[..ov] || !sf.is_char_boundary(ov) {
                return None;
            }
            let mut cand = String::with_capacity(target_len);
            cand.push_str(p);
            cand.push_str(&sf[ov..]);
            if self.matches_all_local(&cand, forbidden) {
                return Some(cand);
            }
            return None;
        }

        // Case B: middle gap available (`target_len > |p| + |sf|`).
        if self.allowed_bytes.is_empty() {
            return None;
        }
        let mid_budget = target_len - p.len() - sf.len();

        // Collect missing `contains` fragments with simple prefix/suffix overlap merging.
        let mut mid_core = String::new();
        for c in &self.contains {
            if p.contains(c.as_str()) || sf.contains(c.as_str()) || mid_core.contains(c.as_str()) {
                continue;
            }
            if mid_core.is_empty() {
                // Trim overlap with suffix of `p` if it helps fit.
                let ov = max_suffix_prefix_overlap(p, c);
                if c.is_char_boundary(ov) {
                    mid_core.push_str(&c[ov..]);
                } else {
                    mid_core.push_str(c);
                }
            } else {
                let ov = max_suffix_prefix_overlap(&mid_core, c);
                if c.is_char_boundary(ov) {
                    mid_core.push_str(&c[ov..]);
                } else {
                    mid_core.push_str(c);
                }
            }
        }
        // Trim trailing overlap with prefix of `sf` if needed to fit `mid_budget`.
        if mid_core.len() > mid_budget {
            let ov = max_suffix_prefix_overlap(&mid_core, sf);
            let cut = mid_core.len() - ov;
            if mid_core.is_char_boundary(cut) {
                mid_core.truncate(cut);
            }
        }
        if mid_core.len() > mid_budget {
            return None;
        }

        let pad_len = mid_budget - mid_core.len();
        let mut cand_bytes = Vec::with_capacity(target_len);

        // Try different padding bytes and single-byte perturbations to avoid `ne_vals`/`forbidden`.
        for attempt in 0..MAX_STR_PERTURB_TRIES {
            let pad_byte = self.allowed_bytes[attempt % self.allowed_bytes.len()];
            cand_bytes.clear();
            cand_bytes.extend_from_slice(p.as_bytes());
            cand_bytes.extend_from_slice(mid_core.as_bytes());
            cand_bytes.resize(p.len() + mid_core.len() + pad_len, pad_byte);
            if pad_len > 0 && attempt >= self.allowed_bytes.len() {
                let pos = p.len() + mid_core.len() + (attempt % pad_len);
                let alt =
                    self.allowed_bytes[(attempt / pad_len.max(1) + 1) % self.allowed_bytes.len()];
                cand_bytes[pos] = alt;
            }
            cand_bytes.extend_from_slice(sf.as_bytes());

            if let Ok(cand) = String::from_utf8(cand_bytes.clone())
                && self.matches_all_local(&cand, forbidden)
            {
                return Some(cand);
            }
            if pad_len == 0 && attempt == 0 {
                // No free padding bytes to vary.
                break;
            }
        }
        None
    }

    fn matches_all_local(&self, cand: &str, forbidden: &HashSet<&str>) -> bool {
        if self.ne_vals.contains(cand) || forbidden.contains(cand) {
            return false;
        }
        if !cand.starts_with(self.max_prefix.as_str()) || !cand.ends_with(self.max_suffix.as_str())
        {
            return false;
        }
        for c in &self.contains {
            if !cand.contains(c.as_str()) {
                return false;
            }
        }
        self.check_charset_str(cand)
    }
}

/// Exact longest overlap length `k <= min(|a|, |b|)` such that `a` ends with `b[..k]`.
fn max_suffix_prefix_overlap(a: &str, b: &str) -> usize {
    let ab = a.as_bytes();
    let bb = b.as_bytes();
    let max_k = ab.len().min(bb.len());
    for k in (1..=max_k).rev() {
        if a.is_char_boundary(ab.len() - k)
            && b.is_char_boundary(k)
            && ab[ab.len() - k..] == bb[..k]
        {
            return k;
        }
    }
    0
}
