//! Symbolic string template (`StrPiece`), finite literal allowlist, 128-bit ASCII charset
//! (`MapleCharSet128`), excluded-substring, and taint domain (`StrDomain`).

use maple_abi::{HAZ_PATH, MapleCharSet128};
use maple_lower::charset::{charset_for_literal_allowlist, hazards_cleared_by_charset};

/// Maximum pieces retained in a [`StrDomain`] template before collapsing.
pub const MAX_STR_PIECES: usize = 32;
/// Maximum concrete literals retained in a finite [`StrDomain::allowlist`].
pub const MAX_ALLOWLIST_ENTRIES: usize = 16;
/// Maximum excluded substrings tracked per [`StrDomain`] or [`StrPiece::Hole`].
pub const MAX_EXCLUDED_SUBSTRINGS: usize = 8;

/// Single segment of a symbolic string template feeding differential noninterference.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StrPiece {
    Lit(String),
    Hole {
        source_bits: u64,
        charset: MapleCharSet128,
        hazards: u64,
        origin_var: Option<String>,
        excluded_substrings: Vec<String>,
    },
}

/// Unified symbolic string, finite literal allowlist, character-set, and taint domain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StrDomain {
    pub pieces: Vec<StrPiece>,
    pub exact_lit: Option<String>,
    pub allowlist: Option<Vec<String>>,
    pub charset: MapleCharSet128,
    pub excluded_substrings: Vec<String>,
    pub source_bits: u64,
    pub hazards: u64,
    pub origin_span: Option<(u32, u32)>,
    /// True when produced by a filesystem canonicalizer (`realpath`, `canonicalize`, etc.).
    pub canonicalized: bool,
    /// True when processed by a backslash quote escaper (`addslashes`, `mysqli_real_escape_string`)
    /// which escapes quotes for SQL but still leaves literal `'`/`"` in W3C XPath 1.0.
    pub backslash_escaped_quotes: bool,
}

impl Default for StrDomain {
    fn default() -> Self {
        Self::unknown_clean()
    }
}

impl StrDomain {
    /// Clean empty constant string `""`.
    pub fn clean_empty() -> Self {
        Self::constant("")
    }

    /// Clean, unconstrained string with zero taint or hazard bits.
    #[inline]
    pub fn clean() -> Self {
        Self::unknown_clean()
    }

    /// Clean exact string literal (preserves `exact_lit`, single-entry allowlist, and charset).
    #[inline]
    pub fn clean_with_lit(s: impl Into<String>) -> Self {
        Self::constant(s)
    }

    /// Returns `true` iff this string carries external taint provenance or active injection hazards.
    #[inline]
    pub const fn is_tainted(&self) -> bool {
        self.source_bits != 0 || self.hazards != 0
    }

    /// Returns `true` iff this domain is a freshly initialized, unpopulated clean state.
    #[inline]
    pub(super) fn is_unpopulated_clean(&self) -> bool {
        !self.is_tainted()
            && self.exact_lit.is_none()
            && self.allowlist.is_none()
            && self.pieces.is_empty()
            && self.excluded_substrings.is_empty()
            && self.charset == MapleCharSet128::ALL
    }

    /// Exact compile-time string literal.
    pub fn constant(s: impl Into<String>) -> Self {
        let s = s.into();
        let charset = MapleCharSet128::from_bytes(s.as_bytes());
        Self {
            pieces: vec![StrPiece::Lit(s.clone())],
            exact_lit: Some(s.clone()),
            allowlist: Some(vec![s]),
            charset,
            excluded_substrings: Vec::new(),
            source_bits: 0,
            hazards: 0,
            origin_span: None,
            canonicalized: false,
            backslash_escaped_quotes: false,
        }
    }

    /// Unknown, untainted string.
    pub fn unknown_clean() -> Self {
        Self {
            pieces: Vec::new(),
            exact_lit: None,
            allowlist: None,
            charset: MapleCharSet128::ALL,
            excluded_substrings: Vec::new(),
            source_bits: 0,
            hazards: 0,
            origin_span: None,
            canonicalized: false,
            backslash_escaped_quotes: false,
        }
    }

    /// Untrusted symbolic string carrying `source_bits` and active `hazards`.
    pub fn tainted(
        source_bits: u64,
        hazards: u64,
        origin_var: Option<String>,
        origin_span: Option<(u32, u32)>,
    ) -> Self {
        Self {
            pieces: vec![StrPiece::Hole {
                source_bits,
                charset: MapleCharSet128::ALL,
                hazards,
                origin_var,
                excluded_substrings: Vec::new(),
            }],
            exact_lit: None,
            allowlist: None,
            charset: MapleCharSet128::ALL,
            excluded_substrings: Vec::new(),
            source_bits,
            hazards,
            origin_span,
            canonicalized: false,
            backslash_escaped_quotes: false,
        }
    }

    /// Universal numeric type theorem: any value narrowed/cast/coerced to a numeric primitive
    /// (`Int`, `Float`, or `Bool`) contains only ASCII digits plus `"+-."` and zero injection
    /// hazards or external string provenance.
    pub fn numeric_clean() -> Self {
        Self {
            pieces: Vec::new(),
            exact_lit: None,
            allowlist: None,
            charset: MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"+-.")),
            excluded_substrings: Vec::new(),
            source_bits: 0,
            hazards: 0,
            origin_span: None,
            canonicalized: false,
            backslash_escaped_quotes: false,
        }
    }

    /// Constructs a [`StrDomain`] restricted to a finite set of constant string literals.
    pub fn from_allowlist(literals: Vec<String>) -> Self {
        let mut dedup: Vec<String> = Vec::new();
        for lit in literals {
            if !dedup.contains(&lit) {
                dedup.push(lit);
                if dedup.len() >= MAX_ALLOWLIST_ENTRIES {
                    break;
                }
            }
        }
        if dedup.is_empty() {
            return Self::unknown_clean();
        }
        if dedup.len() == 1 {
            return Self::constant(dedup.remove(0));
        }
        let charset = charset_for_literal_allowlist(&dedup).unwrap_or(MapleCharSet128::EMPTY);
        Self {
            pieces: Vec::new(),
            exact_lit: None,
            allowlist: Some(dedup),
            charset,
            excluded_substrings: Vec::new(),
            source_bits: 0,
            hazards: 0,
            origin_span: None,
            canonicalized: false,
            backslash_escaped_quotes: false,
        }
    }

    /// Intersects the character domain with `cs` and clears all hazards provably neutralized by it.
    pub fn intersect_charset(&mut self, cs: MapleCharSet128) {
        self.charset = self.charset.intersect(cs);
        let cleared = hazards_cleared_by_charset(self.charset);
        self.hazards &= !cleared;

        for piece in &mut self.pieces {
            if let StrPiece::Hole {
                charset, hazards, ..
            } = piece
            {
                *charset = charset.intersect(cs);
                *hazards &= !hazards_cleared_by_charset(*charset);
            }
        }

        if let Some(lits) = &mut self.allowlist {
            lits.retain(|s| s.bytes().all(|b| b >= 128 || self.charset.contains_byte(b)));
        }
    }

    /// Records that `needle` cannot appear as a substring of this string.
    pub fn exclude_substring(&mut self, needle: String) {
        if needle.is_empty() {
            return;
        }
        if !self.excluded_substrings.contains(&needle)
            && self.excluded_substrings.len() < MAX_EXCLUDED_SUBSTRINGS
        {
            self.excluded_substrings.push(needle.clone());
        }
        for piece in &mut self.pieces {
            if let StrPiece::Hole {
                excluded_substrings,
                ..
            } = piece
                && !excluded_substrings.contains(&needle)
                && excluded_substrings.len() < MAX_EXCLUDED_SUBSTRINGS
            {
                excluded_substrings.push(needle.clone());
            }
        }
        if needle.len() == 1 && needle.as_bytes()[0] < 128 {
            let remove = MapleCharSet128::EMPTY.with_byte(needle.as_bytes()[0]);
            self.intersect_charset(MapleCharSet128::ALL.difference(remove));
        }
    }

    /// Returns `true` iff `needle` is provably absent from every string represented by `self`.
    pub fn excludes_substring(&self, needle: &str) -> bool {
        if self.excluded_substrings.iter().any(|s| s == needle) {
            return true;
        }
        if let Some(lit) = &self.exact_lit {
            return !lit.contains(needle);
        }
        if let Some(lits) = &self.allowlist {
            return !lits.is_empty() && lits.iter().all(|s| !s.contains(needle));
        }
        false
    }

    /// Returns `true` iff parent-directory traversal (`..`) is blocked.
    /// Note: excluding only `"../"` does NOT block bare `".."` or Win32 `"..\\"` (Law 7).
    fn blocks_path_traversal(&self) -> bool {
        self.excluded_substrings.iter().any(|s| s == "..")
            || (hazards_cleared_by_charset(self.charset) & HAZ_PATH) == HAZ_PATH
    }

    /// Returns `true` iff `self` is mathematically proven safe with respect to every hazard bit in
    /// `hazard`.
    pub fn is_provably_safe_for_hazard(&self, hazard: u64) -> bool {
        if (self.hazards & hazard) == 0 {
            return true;
        }
        if self.exact_lit.is_some() {
            return true;
        }
        if let Some(lits) = &self.allowlist
            && !lits.is_empty()
        {
            let allow_cs = charset_for_literal_allowlist(lits).unwrap_or(MapleCharSet128::EMPTY);
            if (hazards_cleared_by_charset(allow_cs) & hazard) == hazard {
                return true;
            }
        }
        let cleared = hazards_cleared_by_charset(self.charset);
        let remaining = hazard & !cleared;
        if remaining == 0 {
            return true;
        }
        if remaining == HAZ_PATH && self.blocks_path_traversal() {
            return true;
        }
        false
    }

    /// Returns the finite literal set represented by `self`, if bounded.
    fn finite_literals(&self) -> Option<Vec<String>> {
        if let Some(lit) = &self.exact_lit {
            Some(vec![lit.clone()])
        } else {
            self.allowlist.clone()
        }
    }

    /// Ordered string concatenation across `parts`, coalescing adjacent literals and bounding
    /// template size to [`MAX_STR_PIECES`].
    pub fn concat(parts: &[Self]) -> Self {
        if parts.is_empty() {
            return Self::clean_empty();
        }
        if parts.len() == 1 {
            return parts[0].clone();
        }

        if parts.iter().all(|p| p.exact_lit.is_some()) {
            let mut combined = String::new();
            for p in parts {
                if let Some(s) = &p.exact_lit {
                    combined.push_str(s);
                }
            }
            return Self::constant(combined);
        }

        let mut pieces: Vec<StrPiece> = Vec::new();
        let mut charset = MapleCharSet128::EMPTY;
        let mut source_bits = 0u64;
        let mut hazards = 0u64;
        let mut origin_span = None;

        for part in parts {
            charset = charset.union(part.charset);
            source_bits |= part.source_bits;
            hazards |= part.hazards;
            if origin_span.is_none() {
                origin_span = part.origin_span;
            }

            if part.pieces.is_empty() {
                if let Some(lit) = &part.exact_lit {
                    push_coalesced_piece(&mut pieces, StrPiece::Lit(lit.clone()));
                } else {
                    push_coalesced_piece(
                        &mut pieces,
                        StrPiece::Hole {
                            source_bits: part.source_bits,
                            charset: part.charset,
                            hazards: part.hazards,
                            origin_var: None,
                            excluded_substrings: part.excluded_substrings.clone(),
                        },
                    );
                }
            } else {
                for piece in &part.pieces {
                    push_coalesced_piece(&mut pieces, piece.clone());
                }
            }
        }

        // Compute finite Cartesian-product allowlist when every part is finite and bounded.
        let allowlist = {
            let mut acc: Option<Vec<String>> = Some(vec![String::new()]);
            for part in parts {
                let Some(cur) = acc.take() else {
                    break;
                };
                let Some(rhs) = part.finite_literals() else {
                    acc = None;
                    break;
                };
                if cur.len().saturating_mul(rhs.len()) > MAX_ALLOWLIST_ENTRIES {
                    acc = None;
                    break;
                }
                let mut next = Vec::with_capacity(cur.len() * rhs.len());
                for a in &cur {
                    for b in &rhs {
                        let mut s = String::with_capacity(a.len() + b.len());
                        s.push_str(a);
                        s.push_str(b);
                        if !next.contains(&s) {
                            next.push(s);
                        }
                    }
                }
                acc = Some(next);
            }
            acc.filter(|v| !v.is_empty())
        };

        let backslash_escaped_quotes = parts.iter().any(|p| p.backslash_escaped_quotes);
        Self {
            pieces,
            exact_lit: None,
            allowlist,
            charset,
            excluded_substrings: Vec::new(),
            source_bits,
            hazards,
            origin_span,
            canonicalized: false,
            backslash_escaped_quotes,
        }
    }

    /// Sound lattice join of two [`StrDomain`] values.
    ///
    /// Preserves finite literal allowlists up to [`MAX_ALLOWLIST_ENTRIES`] when both branches are
    /// finite (exact literals or allowlists), unions charsets, and intersects excluded substrings.
    pub fn join(&self, other: &Self) -> Self {
        let exact_lit = if self.exact_lit == other.exact_lit {
            self.exact_lit.clone()
        } else {
            None
        };

        let allowlist = match (self.finite_literals(), other.finite_literals()) {
            (Some(a), Some(b)) => {
                let mut merged = a;
                let mut overflow = false;
                for lit in b {
                    if !merged.contains(&lit) {
                        if merged.len() >= MAX_ALLOWLIST_ENTRIES {
                            overflow = true;
                            break;
                        }
                        merged.push(lit);
                    }
                }
                if overflow || merged.is_empty() {
                    None
                } else {
                    Some(merged)
                }
            }
            _ => None,
        };

        let charset = self.charset.union(other.charset);
        let source_bits = self.source_bits | other.source_bits;
        let cleared = hazards_cleared_by_charset(charset);
        let hazards = (self.hazards | other.hazards) & !cleared;

        let mut excluded_substrings = Vec::new();
        for excl in &self.excluded_substrings {
            if other.excludes_substring(excl)
                && !excluded_substrings.contains(excl)
                && excluded_substrings.len() < MAX_EXCLUDED_SUBSTRINGS
            {
                excluded_substrings.push(excl.clone());
            }
        }
        for excl in &other.excluded_substrings {
            if self.excludes_substring(excl)
                && !excluded_substrings.contains(excl)
                && excluded_substrings.len() < MAX_EXCLUDED_SUBSTRINGS
            {
                excluded_substrings.push(excl.clone());
            }
        }

        let pieces = if let Some(lit) = &exact_lit {
            vec![StrPiece::Lit(lit.clone())]
        } else if self.pieces == other.pieces {
            self.pieces.clone()
        } else if self.source_bits == 0 && other.source_bits != 0 && !other.pieces.is_empty() {
            other.pieces.clone()
        } else if other.source_bits == 0 && self.source_bits != 0 && !self.pieces.is_empty() {
            self.pieces.clone()
        } else if source_bits != 0 {
            vec![StrPiece::Hole {
                source_bits,
                charset,
                hazards,
                origin_var: None,
                excluded_substrings: excluded_substrings.clone(),
            }]
        } else {
            Vec::new()
        };

        Self {
            pieces,
            exact_lit,
            allowlist,
            charset,
            excluded_substrings,
            source_bits,
            hazards,
            origin_span: self.origin_span.or(other.origin_span),
            canonicalized: self.canonicalized && other.canonicalized,
            backslash_escaped_quotes: self.backslash_escaped_quotes
                || other.backslash_escaped_quotes,
        }
    }
}

/// Strips outer PCRE/regex delimiters (e.g. `/.../i`, `#...#u`, `~...~`) and optional trailing
/// ASCII modifier flags, leaving already-bare patterns untouched.
pub fn strip_regex_delimiters<'a>(pattern: &'a str, lang: &str) -> &'a str {
    let trimmed = pattern.trim();
    let bytes = trimmed.as_bytes();
    if bytes.len() < 2 {
        return pattern;
    }
    let open = bytes[0];
    let is_php = matches!(lang, "php" | "php_only");
    let is_delim = matches!(open, b'/' | b'#' | b'~')
        || (is_php && matches!(open, b'!' | b'%' | b'@' | b';' | b','));
    if !is_delim {
        return pattern;
    }

    // Walk backwards from the end over valid regex flag letters to find the matching closing
    // delimiter.
    let mut close_idx = bytes.len();
    for i in (1..bytes.len()).rev() {
        let b = bytes[i];
        if b == open {
            // Ensure the closing delimiter is not escaped by an odd run of backslashes.
            let mut bs = 0usize;
            let mut k = i;
            while k > 1 && bytes[k - 1] == b'\\' {
                bs += 1;
                k -= 1;
            }
            if bs.is_multiple_of(2) {
                close_idx = i;
            }
            break;
        }
        let is_flag = matches!(
            b,
            b'i' | b'm'
                | b's'
                | b'u'
                | b'x'
                | b'g'
                | b'y'
                | b'A'
                | b'D'
                | b'S'
                | b'U'
                | b'X'
                | b'J'
        );
        if !is_flag {
            return pattern;
        }
    }

    if close_idx < bytes.len() && close_idx >= 1 {
        &trimmed[1..close_idx]
    } else {
        pattern
    }
}

/// Strips an HTTP `Location:` header prefix (case-insensitive) after trimming leading whitespace
/// and optional leading single/double quotes, returning the trimmed value slice if matched.
pub fn strip_location_header_prefix(s: &str) -> Option<&str> {
    let trimmed = s.trim_start().trim_start_matches(['\'', '"']).trim_start();
    if trimmed
        .as_bytes()
        .get(..9)
        .is_some_and(|prefix| prefix.eq_ignore_ascii_case(b"location:"))
    {
        Some(trimmed[9..].trim_start())
    } else {
        None
    }
}

/// Returns `true` iff `s` begins with an HTTP `Location:` header prefix (case-insensitive) after
/// trimming leading whitespace and optional leading single/double quotes (handling both
/// `header("Location: " . $u)` and `header("'Location: " . $u . "'")`).
#[inline]
pub fn is_location_header_prefix(s: &str) -> bool {
    strip_location_header_prefix(s).is_some()
}

/// Returns `true` iff a delimited regex pattern carries trailing flags (`m`, `x`, `A`, `y`) that
/// disable full-string anchoring or free-form whitespace parsing.
pub(super) fn has_disabling_regex_flags(pattern: &str) -> bool {
    let trimmed = pattern.trim();
    let bytes = trimmed.as_bytes();
    if bytes.len() < 2 {
        return false;
    }
    let open = bytes[0];
    for i in (1..bytes.len()).rev() {
        let b = bytes[i];
        if b == open {
            return false;
        }
        if matches!(b, b'm' | b'x' | b'A' | b'y') {
            return true;
        }
    }
    false
}

fn push_coalesced_piece(pieces: &mut Vec<StrPiece>, piece: StrPiece) {
    if let StrPiece::Lit(ref s) = piece {
        if s.is_empty() {
            return;
        }
        if let Some(StrPiece::Lit(prev)) = pieces.last_mut() {
            prev.push_str(s);
            return;
        }
    }
    if pieces.len() < MAX_STR_PIECES {
        pieces.push(piece);
        return;
    }
    // Capacity reached: fold incoming piece conservatively into the trailing hole.
    let (in_src, in_cs, in_haz) = match &piece {
        StrPiece::Lit(s) => (0u64, MapleCharSet128::from_bytes(s.as_bytes()), 0u64),
        StrPiece::Hole {
            source_bits,
            charset,
            hazards,
            ..
        } => (*source_bits, *charset, *hazards),
    };
    if let Some(last) = pieces.last_mut() {
        match last {
            StrPiece::Hole {
                source_bits,
                charset,
                hazards,
                excluded_substrings,
                ..
            } => {
                *source_bits |= in_src;
                *charset = charset.union(in_cs);
                *hazards |= in_haz;
                excluded_substrings.clear();
            }
            StrPiece::Lit(prev) => {
                let prev_cs = MapleCharSet128::from_bytes(prev.as_bytes());
                *last = StrPiece::Hole {
                    source_bits: in_src,
                    charset: prev_cs.union(in_cs),
                    hazards: in_haz,
                    origin_var: None,
                    excluded_substrings: Vec::new(),
                };
            }
        }
    }
}
