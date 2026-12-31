//! Binary `MAPC1` Algebraic Morphism Contract Archive (`#![forbid(unsafe_code)]`, zero deps).
//!
//! Stores mechanically compiled, strictly qualified external library/framework morphism summaries:
//! - Key (24 bytes): `(lang_id, kind, min_arity, max_arity, check_hash32, qual_hash, name_hash)`
//!   with non-zero `qual_hash` strictly enforced so bare ambiguous names can never match.
//! - Value (16 bytes): `(ret_param_mask, sink_param_mask, source_effects, reserved, keep_mask,
//!   sink_effects, flags, provenance_hops)`.
//! - Optional deterministic relative-path symbol table for human/auditor inspection (`--dump`).

use std::collections::BTreeMap;
use std::sync::{Arc, OnceLock};

/// Numeric binary header magic (`'M' 'A' 'P' 'C'`).
pub const MAPC_MAGIC: u32 = 0x4D41_5043;
pub const MAPC_VERSION: u16 = 1;
pub const MAPC_COMPILER_VERSION: u32 = 0x0004_0000;

pub const HEADER_FLAG_HAS_SYMTAB: u16 = 1 << 0;

pub const CONTRACT_KIND_MODULE_FN: u8 = 1;
pub const CONTRACT_KIND_TYPE_METHOD: u8 = 2;
pub const CONTRACT_KIND_CLASS_CTOR: u8 = 3;

pub const SINK_OPEN_REDIRECT: u32 = 1 << 0;
pub const SINK_INSECURE_COOKIE: u32 = 1 << 1;
pub const SINK_XSS_HTML: u32 = 1 << 2;
pub const SINK_SQLI: u32 = 1 << 3;
pub const SINK_CMDI: u32 = 1 << 4;
pub const SINK_PATH_TRAVERSAL: u32 = 1 << 5;
pub const SINK_CRLF: u32 = 1 << 6;
pub const SINK_CODE_EVAL: u32 = 1 << 7;
pub const SINK_SSRF: u32 = 1 << 8;

pub const SOURCE_HTTP_INPUT: u8 = 1 << 0;
pub const SOURCE_ENV_INPUT: u8 = 1 << 1;
pub const SOURCE_NET_INPUT: u8 = 1 << 2;

pub const FLAG_PROVEN_PASSTHROUGH: u16 = 1 << 0;
pub const FLAG_PROVEN_SANITIZER: u16 = 1 << 1;
pub const FLAG_PROVEN_SINK: u16 = 1 << 2;
pub const FLAG_PROVEN_SOURCE: u16 = 1 << 3;
pub const FLAG_RETURNS_ERR_TUPLE: u16 = 1 << 4;
pub const FLAG_TOTAL_SAFE_INT: u16 = 1 << 5;
pub const FLAG_STRIP_SLASH: u16 = 1 << 6;
pub const FLAG_BACKSLASH_ESCAPES_QUOTES: u16 = 1 << 7;

const HEADER_BYTES: usize = 32;
const RECORD_BYTES: usize = 40;

/// Maps an Ironoak language key to its canonical contract archive language-family ID.
pub fn contract_lang_id(language: &str) -> Option<u8> {
    match language {
        "python" => Some(1),
        "go" => Some(2),
        "javascript" | "typescript" => Some(3),
        "php" | "php_only" => Some(4),
        "ruby" => Some(5),
        "java" => Some(6),
        "csharp" => Some(7),
        "rust" => Some(8),
        "c" | "cpp" => Some(9),
        "kotlin" => Some(10),
        "swift" => Some(11),
        _ => None,
    }
}

/// Maps a contract language-family ID back to its Ironoak language display key.
pub fn contract_lang_name(lang_id: u8) -> &'static str {
    match lang_id {
        1 => "python",
        2 => "go",
        3 => "javascript",
        4 => "php",
        5 => "ruby",
        6 => "java",
        7 => "csharp",
        8 => "rust",
        9 => "cpp",
        10 => "kotlin",
        11 => "swift",
        _ => "other",
    }
}

/// Deterministic 64-bit FNV-1a + SplitMix64 avalanche hash. Always returns `>= 1` for non-empty inputs.
#[inline]
pub fn contract_hash64(s: &str) -> u64 {
    if s.is_empty() {
        return 0;
    }
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in s.as_bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h ^= h >> 30;
    h = h.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    h ^= h >> 27;
    h = h.wrapping_mul(0x94d0_49bb_1331_11eb);
    h ^= h >> 31;
    h.max(1)
}

/// Independent secondary 32-bit check hash over `(qualifier, name)` for 96-bit collision resistance.
#[inline]
pub fn contract_check_hash32(qualifier: &str, name: &str) -> u32 {
    let mut h: u64 = 0x517c_c1b7_2722_0a95;
    for &b in qualifier.as_bytes() {
        h = h.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ (b as u64);
    }
    h ^= 0xff;
    for &b in name.as_bytes() {
        h = h.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ (b as u64);
    }
    ((h >> 32) ^ h) as u32
}

/// Binary archive provenance header (32 bytes on disk).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ContractHeader {
    pub magic: u32,
    pub version: u16,
    pub flags: u16,
    pub compiler_version: u32,
    pub source_tree_count: u32,
    pub file_count: u32,
    pub record_count: u32,
    pub symtab_bytes: u32,
    pub reserved: u32,
}

impl Default for ContractHeader {
    fn default() -> Self {
        Self {
            magic: MAPC_MAGIC,
            version: MAPC_VERSION,
            flags: 0,
            compiler_version: MAPC_COMPILER_VERSION,
            source_tree_count: 0,
            file_count: 0,
            record_count: 0,
            symtab_bytes: 0,
            reserved: 0,
        }
    }
}

/// Strictly qualified contract lookup key (24 bytes on disk).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ContractKey {
    pub lang_id: u8,
    pub kind: u8,
    pub qual_hash: u64,
    pub name_hash: u64,
    pub check_hash32: u32,
    pub min_arity: u8,
    pub max_arity: u8,
}

impl ContractKey {
    /// Builds a strictly qualified key. Returns `None` if `qualifier` or `name` is empty.
    pub fn new(
        lang_id: u8,
        kind: u8,
        qualifier: &str,
        name: &str,
        min_arity: u8,
        max_arity: u8,
    ) -> Option<Self> {
        let qual_hash = contract_hash64(qualifier);
        let name_hash = contract_hash64(name);
        if qual_hash == 0 || name_hash == 0 {
            return None;
        }
        Some(Self {
            lang_id,
            kind,
            qual_hash,
            name_hash,
            check_hash32: contract_check_hash32(qualifier, name),
            min_arity,
            max_arity: max_arity.max(min_arity),
        })
    }

    #[inline]
    fn identity_tuple(self) -> (u8, u8, u64, u64, u32) {
        (
            self.lang_id,
            self.kind,
            self.qual_hash,
            self.name_hash,
            self.check_hash32,
        )
    }
}

/// Compact 16-byte Algebraic Morphism Summary value.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ContractValue {
    /// Bit `i` set iff argument `i` (`0..8`) flows to the return value.
    pub ret_param_mask: u8,
    /// Bit `i` set iff argument `i` (`0..8`) reaches `sink_effects`.
    pub sink_param_mask: u8,
    /// Native external source bitmask (`SOURCE_*`).
    pub source_effects: u8,
    pub reserved: u8,
    /// Low 16 bits = `CharSet::may` survival mask; high 16 bits = `CharSet::gen` added mask.
    pub keep_mask: u32,
    /// Existing Maple RFC/POSIX sink axiom bitmask (`SINK_*`).
    pub sink_effects: u32,
    /// Provenance & algebraic behavior flags (`FLAG_*`).
    pub flags: u16,
    /// Number of interprocedural hops that derived this summary (`0` = direct).
    pub provenance_hops: u16,
}

const _: () = assert!(std::mem::size_of::<ContractValue>() == 16);

impl ContractValue {
    #[inline]
    pub const fn keep_may_bits(self) -> u16 {
        (self.keep_mask & 0xFFFF) as u16
    }

    #[inline]
    pub const fn gen_may_bits(self) -> u16 {
        ((self.keep_mask >> 16) & 0xFFFF) as u16
    }

    /// Returns `true` iff this summary carries at least one actionable morphism effect.
    #[inline]
    pub const fn is_nontrivial(self) -> bool {
        self.ret_param_mask != 0
            || self.sink_effects != 0
            || self.source_effects != 0
            || (self.flags & (FLAG_RETURNS_ERR_TUPLE | FLAG_TOTAL_SAFE_INT)) != 0
    }

    /// Sound join of two contracts for the exact same key (retains intersection of safety guarantees
    /// and union of reachable sinks).
    pub const fn join(self, other: Self) -> Self {
        let ret_param_mask = self.ret_param_mask | other.ret_param_mask;
        let keep_may = match (self.ret_param_mask != 0, other.ret_param_mask != 0) {
            (true, true) => self.keep_may_bits() | other.keep_may_bits(),
            (true, false) => self.keep_may_bits(),
            (false, true) => other.keep_may_bits(),
            (false, false) => 0xFFFF,
        };
        let gen_may = self.gen_may_bits() | other.gen_may_bits();
        let sink_effects = self.sink_effects | other.sink_effects;
        let sink_param_mask = self.sink_param_mask | other.sink_param_mask;
        let source_effects = self.source_effects | other.source_effects;
        let mut flags = (self.flags | other.flags)
            & !(FLAG_PROVEN_PASSTHROUGH
                | FLAG_PROVEN_SANITIZER
                | FLAG_STRIP_SLASH
                | FLAG_BACKSLASH_ESCAPES_QUOTES);
        let self_bs = (self.flags & FLAG_BACKSLASH_ESCAPES_QUOTES) != 0;
        let other_bs = (other.flags & FLAG_BACKSLASH_ESCAPES_QUOTES) != 0;
        let self_strips_quotes =
            self.ret_param_mask != 0 && (self.keep_may_bits() & ((1 << 2) | (1 << 3))) == 0;
        let other_strips_quotes =
            other.ret_param_mask != 0 && (other.keep_may_bits() & ((1 << 2) | (1 << 3))) == 0;
        let joined_bs = (self_bs || other_bs)
            && (self.ret_param_mask == 0 || self_bs || self_strips_quotes)
            && (other.ret_param_mask == 0 || other_bs || other_strips_quotes);
        if ret_param_mask != 0 {
            if keep_may == 0xFFFF && !joined_bs {
                flags |= FLAG_PROVEN_PASSTHROUGH;
            } else {
                flags |= FLAG_PROVEN_SANITIZER;
                if joined_bs {
                    flags |= FLAG_BACKSLASH_ESCAPES_QUOTES;
                }
                if (keep_may & (1 << 14)) == 0 {
                    flags |= FLAG_STRIP_SLASH;
                }
            }
        }
        if sink_effects != 0 {
            flags |= FLAG_PROVEN_SINK;
        }
        if source_effects != 0 {
            flags |= FLAG_PROVEN_SOURCE;
        }
        let hops = if self.provenance_hops <= other.provenance_hops {
            self.provenance_hops
        } else {
            other.provenance_hops
        };
        Self {
            ret_param_mask,
            sink_param_mask,
            source_effects,
            reserved: 0,
            keep_mask: (keep_may as u32) | ((gen_may as u32) << 16),
            sink_effects,
            flags,
            provenance_hops: hops,
        }
    }
}

/// One fixed-size record in a `.mapc` archive.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ContractRecord {
    pub key: ContractKey,
    pub value: ContractValue,
}

/// Optional relative-path audit metadata stored alongside each record when compiled with symtab.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContractSymbolMeta {
    pub qualifier: String,
    pub name: String,
    pub source_rel_path: String,
}

/// In-memory loaded `MAPC1` archive supporting `O(log N)` strictly qualified lookups.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ContractArchive {
    pub header: ContractHeader,
    pub records: Vec<ContractRecord>,
    pub symbols: Vec<ContractSymbolMeta>,
}

impl ContractArchive {
    /// Builds a deterministic, sorted, deduplicated archive from raw entries.
    pub fn build(
        source_tree_count: u32,
        file_count: u32,
        entries: Vec<(ContractKey, ContractValue, Option<ContractSymbolMeta>)>,
    ) -> Self {
        let mut map: BTreeMap<ContractKey, (ContractValue, Option<ContractSymbolMeta>)> =
            BTreeMap::new();
        for (key, val, meta) in entries {
            if key.qual_hash == 0 || key.name_hash == 0 || !val.is_nontrivial() {
                continue;
            }
            map.entry(key)
                .and_modify(|(prev_v, prev_m)| {
                    *prev_v = prev_v.join(val);
                    if prev_m.is_none() {
                        *prev_m = meta.clone();
                    }
                })
                .or_insert((val, meta));
        }

        let has_all_sym = !map.is_empty() && map.values().all(|(_, m)| m.is_some());
        let mut records = Vec::with_capacity(map.len());
        let mut symbols = if has_all_sym {
            Vec::with_capacity(map.len())
        } else {
            Vec::new()
        };
        for (key, (value, meta)) in map {
            records.push(ContractRecord { key, value });
            if has_all_sym && let Some(m) = meta {
                symbols.push(m);
            }
        }

        let header = ContractHeader {
            magic: MAPC_MAGIC,
            version: MAPC_VERSION,
            flags: if has_all_sym {
                HEADER_FLAG_HAS_SYMTAB
            } else {
                0
            },
            compiler_version: MAPC_COMPILER_VERSION,
            source_tree_count,
            file_count,
            record_count: records.len() as u32,
            symtab_bytes: 0,
            reserved: 0,
        };
        Self {
            header,
            records,
            symbols,
        }
    }

    /// Merges another archive into `self`, preserving deterministic sorted order and provenance counts.
    pub fn merge(&mut self, other: &Self) {
        let total_trees = self
            .header
            .source_tree_count
            .saturating_add(other.header.source_tree_count);
        let total_files = self
            .header
            .file_count
            .saturating_add(other.header.file_count);
        let mut entries = Vec::with_capacity(self.records.len() + other.records.len());
        for (i, r) in self.records.iter().enumerate() {
            entries.push((r.key, r.value, self.symbols.get(i).cloned()));
        }
        for (i, r) in other.records.iter().enumerate() {
            entries.push((r.key, r.value, other.symbols.get(i).cloned()));
        }
        *self = Self::build(total_trees, total_files, entries);
    }

    /// Looks up a strictly qualified external contract matching `(language, kind, qualifier, name, arity)`.
    /// Never matches when `qualifier` or `name` is empty (`qual_hash == 0` is forbidden).
    pub fn lookup(
        &self,
        language: &str,
        kind: u8,
        qualifier: &str,
        name: &str,
        arity: usize,
    ) -> Option<&ContractValue> {
        if self.records.is_empty() || qualifier.is_empty() || name.is_empty() {
            return None;
        }
        let lang_id = contract_lang_id(language)?;
        let qual_hash = contract_hash64(qualifier);
        let name_hash = contract_hash64(name);
        let check_hash32 = contract_check_hash32(qualifier, name);
        let target = (lang_id, kind, qual_hash, name_hash, check_hash32);
        let arity_u8 = arity.min(255) as u8;

        let idx = self
            .records
            .partition_point(|r| r.key.identity_tuple() < target);
        let mut best: Option<(u8, &ContractValue)> = None;
        for rec in &self.records[idx..] {
            if rec.key.identity_tuple() != target {
                break;
            }
            if arity_u8 >= rec.key.min_arity && arity_u8 <= rec.key.max_arity {
                let span = rec.key.max_arity.saturating_sub(rec.key.min_arity);
                if best.is_none_or(|(best_span, _)| span < best_span) {
                    best = Some((span, &rec.value));
                }
            }
        }
        best.map(|(_, v)| v)
    }

    /// Serializes this archive into deterministic little-endian `MAPC1` bytes.
    pub fn to_bytes(&self, include_symtab: bool) -> Vec<u8> {
        let emit_symtab = include_symtab && self.symbols.len() == self.records.len();
        let mut sym_buf = Vec::new();
        if emit_symtab {
            for sym in &self.symbols {
                write_str_u16(&mut sym_buf, &sym.qualifier);
                write_str_u16(&mut sym_buf, &sym.name);
                write_str_u16(&mut sym_buf, &sym.source_rel_path);
            }
        }

        let flags = if emit_symtab {
            HEADER_FLAG_HAS_SYMTAB
        } else {
            0
        };
        let total = HEADER_BYTES + self.records.len() * RECORD_BYTES + sym_buf.len();
        let mut out = Vec::with_capacity(total);

        out.extend_from_slice(&MAPC_MAGIC.to_le_bytes());
        out.extend_from_slice(&MAPC_VERSION.to_le_bytes());
        out.extend_from_slice(&flags.to_le_bytes());
        out.extend_from_slice(&self.header.compiler_version.to_le_bytes());
        out.extend_from_slice(&self.header.source_tree_count.to_le_bytes());
        out.extend_from_slice(&self.header.file_count.to_le_bytes());
        out.extend_from_slice(&(self.records.len() as u32).to_le_bytes());
        out.extend_from_slice(&(sym_buf.len() as u32).to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());

        for rec in &self.records {
            let k = rec.key;
            let v = rec.value;
            out.push(k.lang_id);
            out.push(k.kind);
            out.push(k.min_arity);
            out.push(k.max_arity);
            out.extend_from_slice(&k.check_hash32.to_le_bytes());
            out.extend_from_slice(&k.qual_hash.to_le_bytes());
            out.extend_from_slice(&k.name_hash.to_le_bytes());

            out.push(v.ret_param_mask);
            out.push(v.sink_param_mask);
            out.push(v.source_effects);
            out.push(v.reserved);
            out.extend_from_slice(&v.keep_mask.to_le_bytes());
            out.extend_from_slice(&v.sink_effects.to_le_bytes());
            out.extend_from_slice(&v.flags.to_le_bytes());
            out.extend_from_slice(&v.provenance_hops.to_le_bytes());
        }
        out.extend_from_slice(&sym_buf);
        out
    }

    /// Parses and validates a binary `MAPC1` archive, rejecting corrupt headers or zero qualifiers.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() < HEADER_BYTES {
            return Err(format!(
                "MAPC archive too short ({} < {HEADER_BYTES} bytes)",
                bytes.len()
            ));
        }
        let magic = read_u32(bytes, 0)?;
        if magic != MAPC_MAGIC {
            return Err(format!("invalid MAPC magic: 0x{magic:08x}"));
        }
        let version = read_u16(bytes, 4)?;
        if version != MAPC_VERSION {
            return Err(format!("unsupported MAPC version: {version}"));
        }
        let flags = read_u16(bytes, 6)?;
        let compiler_version = read_u32(bytes, 8)?;
        let source_tree_count = read_u32(bytes, 12)?;
        let file_count = read_u32(bytes, 16)?;
        let record_count = read_u32(bytes, 20)?;
        let symtab_bytes = read_u32(bytes, 24)?;
        let reserved = read_u32(bytes, 28)?;

        let rec_bytes = (record_count as usize)
            .checked_mul(RECORD_BYTES)
            .ok_or_else(|| "MAPC record_count overflow".to_string())?;
        let sym_start = HEADER_BYTES
            .checked_add(rec_bytes)
            .ok_or_else(|| "MAPC offset overflow".to_string())?;
        let expected_len = sym_start
            .checked_add(symtab_bytes as usize)
            .ok_or_else(|| "MAPC symtab overflow".to_string())?;
        if bytes.len() < expected_len {
            return Err(format!(
                "MAPC truncated: got {} bytes, need {expected_len}",
                bytes.len()
            ));
        }

        let mut records: Vec<ContractRecord> = Vec::with_capacity(record_count as usize);
        let mut off = HEADER_BYTES;
        for _ in 0..record_count {
            let lang_id = bytes[off];
            let kind = bytes[off + 1];
            let min_arity = bytes[off + 2];
            let max_arity = bytes[off + 3];
            let check_hash32 = read_u32(bytes, off + 4)?;
            let qual_hash = read_u64(bytes, off + 8)?;
            let name_hash = read_u64(bytes, off + 16)?;
            if qual_hash == 0 || name_hash == 0 {
                return Err("MAPC invariant violation: zero qualifier or symbol hash".to_string());
            }

            let ret_param_mask = bytes[off + 24];
            let sink_param_mask = bytes[off + 25];
            let source_effects = bytes[off + 26];
            let val_reserved = bytes[off + 27];
            let keep_mask = read_u32(bytes, off + 28)?;
            let sink_effects = read_u32(bytes, off + 32)?;
            let val_flags = read_u16(bytes, off + 36)?;
            let provenance_hops = read_u16(bytes, off + 38)?;

            let key = ContractKey {
                lang_id,
                kind,
                qual_hash,
                name_hash,
                check_hash32,
                min_arity,
                max_arity,
            };
            if let Some(prev) = records.last()
                && key < prev.key
            {
                return Err("MAPC records are not sorted".to_string());
            }
            records.push(ContractRecord {
                key,
                value: ContractValue {
                    ret_param_mask,
                    sink_param_mask,
                    source_effects,
                    reserved: val_reserved,
                    keep_mask,
                    sink_effects,
                    flags: val_flags,
                    provenance_hops,
                },
            });
            off += RECORD_BYTES;
        }

        let mut symbols = Vec::new();
        if (flags & HEADER_FLAG_HAS_SYMTAB) != 0 && symtab_bytes > 0 {
            let mut cur = sym_start;
            let end = sym_start + (symtab_bytes as usize);
            symbols.reserve(record_count as usize);
            for _ in 0..record_count {
                let qualifier = read_str_u16(bytes, &mut cur, end)?;
                let name = read_str_u16(bytes, &mut cur, end)?;
                let source_rel_path = read_str_u16(bytes, &mut cur, end)?;
                symbols.push(ContractSymbolMeta {
                    qualifier,
                    name,
                    source_rel_path,
                });
            }
        }

        Ok(Self {
            header: ContractHeader {
                magic,
                version,
                flags,
                compiler_version,
                source_tree_count,
                file_count,
                record_count,
                symtab_bytes,
                reserved,
            },
            records,
            symbols,
        })
    }

    /// Formats a compact human-readable summary of archive provenance & record counts.
    pub fn format_stats(&self) -> String {
        let mut passthrough = 0usize;
        let mut sanitizers = 0usize;
        let mut sinks = 0usize;
        let mut sources = 0usize;
        let mut by_lang: BTreeMap<u8, usize> = BTreeMap::new();
        for rec in &self.records {
            *by_lang.entry(rec.key.lang_id).or_default() += 1;
            if (rec.value.flags & FLAG_PROVEN_PASSTHROUGH) != 0 {
                passthrough += 1;
            }
            if (rec.value.flags & FLAG_PROVEN_SANITIZER) != 0 {
                sanitizers += 1;
            }
            if (rec.value.flags & FLAG_PROVEN_SINK) != 0 {
                sinks += 1;
            }
            if (rec.value.flags & FLAG_PROVEN_SOURCE) != 0 {
                sources += 1;
            }
        }
        let mut out = format!(
            "MAPC v{} (compiler 0x{:08x}) | trees={} files={} records={} | passthrough={} sanitizers={} sinks={} sources={}\n",
            self.header.version,
            self.header.compiler_version,
            self.header.source_tree_count,
            self.header.file_count,
            self.records.len(),
            passthrough,
            sanitizers,
            sinks,
            sources,
        );
        for (lid, cnt) in by_lang {
            out.push_str(&format!(
                "  lang={} ({lid}): {cnt}\n",
                contract_lang_name(lid)
            ));
        }
        out
    }

    /// Formats every record in the archive for full provenance audit (`--dump`).
    pub fn format_dump(&self, lang_filter: Option<u8>) -> String {
        let mut out = self.format_stats();
        for (i, rec) in self.records.iter().enumerate() {
            if let Some(lf) = lang_filter
                && rec.key.lang_id != lf
            {
                continue;
            }
            let lang_s = contract_lang_name(rec.key.lang_id);
            let k_ch = match rec.key.kind {
                CONTRACT_KIND_MODULE_FN => 'F',
                CONTRACT_KIND_TYPE_METHOD => 'M',
                CONTRACT_KIND_CLASS_CTOR => 'C',
                _ => '?',
            };
            let v = rec.value;
            if let Some(sym) = self.symbols.get(i) {
                out.push_str(&format!(
                    "[{lang_s}:{k_ch}] {}::{} arity={}..={} ret=0x{:02x} keep=0x{:04x} sink=0x{:02x}(p=0x{:02x}) src=0x{:02x} flags=0x{:04x} hops={} <- {}\n",
                    sym.qualifier,
                    sym.name,
                    rec.key.min_arity,
                    rec.key.max_arity,
                    v.ret_param_mask,
                    v.keep_may_bits(),
                    v.sink_effects,
                    v.sink_param_mask,
                    v.source_effects,
                    v.flags,
                    v.provenance_hops,
                    sym.source_rel_path,
                ));
            } else {
                out.push_str(&format!(
                    "[{lang_s}:{k_ch}] 0x{:016x}::0x{:016x} arity={}..={} ret=0x{:02x} keep=0x{:04x} sink=0x{:02x}(p=0x{:02x}) src=0x{:02x} flags=0x{:04x} hops={}\n",
                    rec.key.qual_hash,
                    rec.key.name_hash,
                    rec.key.min_arity,
                    rec.key.max_arity,
                    v.ret_param_mask,
                    v.keep_may_bits(),
                    v.sink_effects,
                    v.sink_param_mask,
                    v.source_effects,
                    v.flags,
                    v.provenance_hops,
                ));
            }
        }
        out
    }
}

/// Loads the single-binary embedded `MAPC1` archive compiled offline from real open-source
/// standard libraries and web frameworks (`crates/maple-core/data/stdlib_frameworks.mapc`).
/// Decoded once lazily via `OnceLock` (`#![forbid(unsafe_code)]`, zero third-party deps).
pub fn default_embedded_contracts() -> Arc<ContractArchive> {
    static EMBEDDED: OnceLock<Arc<ContractArchive>> = OnceLock::new();
    Arc::clone(EMBEDDED.get_or_init(|| {
        let bytes = include_bytes!("../data/stdlib_frameworks.mapc");
        Arc::new(ContractArchive::from_bytes(bytes).unwrap_or_else(|_| ContractArchive::default()))
    }))
}

fn write_str_u16(dst: &mut Vec<u8>, s: &str) {
    let bytes = s.as_bytes();
    let len = bytes.len().min(u16::MAX as usize) as u16;
    dst.extend_from_slice(&len.to_le_bytes());
    dst.extend_from_slice(&bytes[..len as usize]);
}

fn read_str_u16(src: &[u8], cur: &mut usize, end: usize) -> Result<String, String> {
    if *cur + 2 > end {
        return Err("MAPC symtab truncated length".to_string());
    }
    let len = u16::from_le_bytes([src[*cur], src[*cur + 1]]) as usize;
    *cur += 2;
    if *cur + len > end {
        return Err("MAPC symtab truncated string".to_string());
    }
    let s = std::str::from_utf8(&src[*cur..*cur + len])
        .map_err(|_| "MAPC symtab invalid utf-8".to_string())?
        .to_string();
    *cur += len;
    Ok(s)
}

fn read_u16(src: &[u8], off: usize) -> Result<u16, String> {
    let slice: [u8; 2] = src
        .get(off..off + 2)
        .and_then(|s| s.try_into().ok())
        .ok_or_else(|| "MAPC truncated u16".to_string())?;
    Ok(u16::from_le_bytes(slice))
}

fn read_u32(src: &[u8], off: usize) -> Result<u32, String> {
    let slice: [u8; 4] = src
        .get(off..off + 4)
        .and_then(|s| s.try_into().ok())
        .ok_or_else(|| "MAPC truncated u32".to_string())?;
    Ok(u32::from_le_bytes(slice))
}

fn read_u64(src: &[u8], off: usize) -> Result<u64, String> {
    let slice: [u8; 8] = src
        .get(off..off + 8)
        .and_then(|s| s.try_into().ok())
        .ok_or_else(|| "MAPC truncated u64".to_string())?;
    Ok(u64::from_le_bytes(slice))
}
