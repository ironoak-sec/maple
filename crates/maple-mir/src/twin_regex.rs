//! Zero-dependency pure-Rust Thompson-NFA regular expression matcher and
//! minimal concrete witness synthesizer for [`crate::twin`].

/// Strips `/pattern/flags` delimiters when present.
pub(crate) fn strip_regex_delimiters(raw: &str) -> &str {
    let s = raw.trim();
    if let Some(rest) = s.strip_prefix('/')
        && let Some(pos) = rest.rfind('/')
        && rest[pos + 1..].bytes().all(|b| b.is_ascii_alphabetic())
    {
        return &rest[..pos];
    }
    s
}

/// Synthesizes a minimal concrete string matching a simple anchored regex/allowlist literal.
pub(crate) fn synthesize_from_regex(raw: &str) -> Option<String> {
    let pat = strip_regex_delimiters(raw);
    let inner = pat
        .strip_prefix("^")
        .or_else(|| pat.strip_prefix("\\A"))?
        .strip_suffix("$")
        .or_else(|| pat.strip_suffix("\\z"))
        .or_else(|| pat.strip_suffix("\\Z"))?;
    let inner = inner
        .strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))
        .unwrap_or(inner);
    let first_alt = inner.split('|').next()?;
    let mut out = String::new();
    let bytes = first_alt.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' if i + 1 < bytes.len() => {
                match bytes[i + 1] {
                    b'd' => out.push('1'),
                    b'w' => out.push('a'),
                    b's' => out.push(' '),
                    c => out.push(c as char),
                }
                i += 2;
            }
            b'[' => {
                let end = first_alt[i + 1..].find(']')?;
                let cls = &first_alt[i + 1..i + 1 + end];
                let ch = cls
                    .bytes()
                    .find(|b| b.is_ascii_alphanumeric())
                    .map_or('a', |b| b as char);
                out.push(ch);
                i += end + 2;
            }
            b'*' | b'+' | b'?' => i += 1,
            b'{' => {
                if let Some(e) = first_alt[i + 1..].find('}') {
                    i += e + 2;
                } else {
                    i += 1;
                }
            }
            b'.' => {
                out.push('a');
                i += 1;
            }
            c if c.is_ascii_graphic() => {
                out.push(c as char);
                i += 1;
            }
            _ => i += 1,
        }
    }
    (!out.is_empty()).then_some(out)
}

#[derive(Clone, Debug)]
enum ReNode {
    Lit(u8),
    Any,
    Class {
        negated: bool,
        bits: [u64; 2],
    },
    StartAnchor,
    EndAnchor,
    Seq(Vec<ReNode>),
    Alt(Vec<ReNode>),
    Repeat {
        inner: Box<ReNode>,
        min: usize,
        max: Option<usize>,
    },
}

/// Evaluates whether `raw_pat` matches `text` (fullmatch or unanchored search).
pub(crate) fn regex_matches(raw_pat: &str, text: &str, fullmatch: bool) -> bool {
    let pat = strip_regex_delimiters(raw_pat);
    let Some(ast) = parse_regex(pat) else {
        return false;
    };
    let bytes = text.as_bytes();
    if fullmatch {
        match_node(&ast, bytes, 0).contains(&bytes.len())
    } else {
        for start in 0..=bytes.len() {
            if !match_node(&ast, bytes, start).is_empty() {
                return true;
            }
        }
        false
    }
}

/// Replaces all non-overlapping matches of `raw_pat` in `text` with `repl`.
pub(crate) fn regex_replace_all(raw_pat: &str, text: &str, repl: &str) -> Option<String> {
    let pat = strip_regex_delimiters(raw_pat);
    let ast = parse_regex(pat)?;
    let bytes = text.as_bytes();
    let mut out = String::with_capacity(text.len());
    let mut i = 0usize;
    while i < bytes.len() {
        let ends = match_node(&ast, bytes, i);
        if let Some(&best_end) = ends.iter().filter(|&&e| e > i).max() {
            out.push_str(repl);
            i = best_end;
        } else {
            out.push(bytes[i] as char);
            i += 1;
        }
    }
    Some(out)
}

fn match_node(node: &ReNode, bytes: &[u8], pos: usize) -> Vec<usize> {
    match node {
        ReNode::Lit(c) => {
            if bytes.get(pos) == Some(c) {
                vec![pos + 1]
            } else {
                Vec::new()
            }
        }
        ReNode::Any => {
            if pos < bytes.len() && bytes[pos] != b'\n' {
                vec![pos + 1]
            } else {
                Vec::new()
            }
        }
        ReNode::Class { negated, bits } => {
            if let Some(&b) = bytes.get(pos) {
                let in_set = if b < 128 {
                    (bits[(b / 64) as usize] & (1u64 << (b % 64))) != 0
                } else {
                    false
                };
                if in_set != *negated {
                    vec![pos + 1]
                } else {
                    Vec::new()
                }
            } else {
                Vec::new()
            }
        }
        ReNode::StartAnchor => {
            if pos == 0 {
                vec![pos]
            } else {
                Vec::new()
            }
        }
        ReNode::EndAnchor => {
            if pos == bytes.len() {
                vec![pos]
            } else {
                Vec::new()
            }
        }
        ReNode::Seq(items) => {
            let mut cur = vec![pos];
            for item in items {
                let mut next = Vec::new();
                for p in cur {
                    for np in match_node(item, bytes, p) {
                        if !next.contains(&np) {
                            next.push(np);
                        }
                    }
                }
                if next.is_empty() {
                    return Vec::new();
                }
                cur = next;
            }
            cur
        }
        ReNode::Alt(alts) => {
            let mut out = Vec::new();
            for a in alts {
                for np in match_node(a, bytes, pos) {
                    if !out.contains(&np) {
                        out.push(np);
                    }
                }
            }
            out
        }
        ReNode::Repeat { inner, min, max } => {
            let mut out = Vec::new();
            let mut frontier = vec![pos];
            let cap = max.unwrap_or(bytes.len().saturating_sub(pos).saturating_add(1));
            for count in 0..=cap {
                if count >= *min {
                    for &p in &frontier {
                        if !out.contains(&p) {
                            out.push(p);
                        }
                    }
                }
                if count == cap {
                    break;
                }
                let mut next = Vec::new();
                for p in frontier {
                    for np in match_node(inner, bytes, p) {
                        if np > p && !next.contains(&np) {
                            next.push(np);
                        }
                    }
                }
                if next.is_empty() {
                    break;
                }
                frontier = next;
            }
            out
        }
    }
}

fn parse_regex(pat: &str) -> Option<ReNode> {
    let bytes = pat.as_bytes();
    let mut i = 0usize;
    let node = parse_alt(bytes, &mut i)?;
    (i == bytes.len()).then_some(node)
}

fn parse_alt(b: &[u8], i: &mut usize) -> Option<ReNode> {
    let mut alts = vec![parse_seq(b, i)?];
    while *i < b.len() && b[*i] == b'|' {
        *i += 1;
        alts.push(parse_seq(b, i)?);
    }
    Some(if alts.len() == 1 {
        alts.pop()?
    } else {
        ReNode::Alt(alts)
    })
}

fn parse_seq(b: &[u8], i: &mut usize) -> Option<ReNode> {
    let mut seq = Vec::new();
    while *i < b.len() && !matches!(b[*i], b'|' | b')') {
        let mut atom = parse_atom(b, i)?;
        if *i < b.len() {
            match b[*i] {
                b'*' => {
                    *i += 1;
                    atom = ReNode::Repeat {
                        inner: Box::new(atom),
                        min: 0,
                        max: None,
                    };
                }
                b'+' => {
                    *i += 1;
                    atom = ReNode::Repeat {
                        inner: Box::new(atom),
                        min: 1,
                        max: None,
                    };
                }
                b'?' => {
                    *i += 1;
                    atom = ReNode::Repeat {
                        inner: Box::new(atom),
                        min: 0,
                        max: Some(1),
                    };
                }
                b'{' => {
                    if let Some((min, max, end)) = parse_quantifier(b, *i) {
                        *i = end;
                        atom = ReNode::Repeat {
                            inner: Box::new(atom),
                            min,
                            max,
                        };
                    }
                }
                _ => {}
            }
        }
        seq.push(atom);
    }
    Some(ReNode::Seq(seq))
}

fn parse_quantifier(b: &[u8], start: usize) -> Option<(usize, Option<usize>, usize)> {
    let mut j = start + 1;
    let mut min = 0usize;
    let mut saw_d = false;
    while j < b.len() && b[j].is_ascii_digit() {
        saw_d = true;
        min = min
            .saturating_mul(10)
            .saturating_add((b[j] - b'0') as usize);
        j += 1;
    }
    if !saw_d || j >= b.len() {
        return None;
    }
    if b[j] == b'}' {
        return Some((min, Some(min), j + 1));
    }
    if b[j] != b',' {
        return None;
    }
    j += 1;
    if j < b.len() && b[j] == b'}' {
        return Some((min, None, j + 1));
    }
    let mut max = 0usize;
    let mut saw_m = false;
    while j < b.len() && b[j].is_ascii_digit() {
        saw_m = true;
        max = max
            .saturating_mul(10)
            .saturating_add((b[j] - b'0') as usize);
        j += 1;
    }
    if saw_m && j < b.len() && b[j] == b'}' {
        Some((min, Some(max), j + 1))
    } else {
        None
    }
}

fn parse_atom(b: &[u8], i: &mut usize) -> Option<ReNode> {
    match b[*i] {
        b'^' => {
            *i += 1;
            Some(ReNode::StartAnchor)
        }
        b'$' => {
            *i += 1;
            Some(ReNode::EndAnchor)
        }
        b'.' => {
            *i += 1;
            Some(ReNode::Any)
        }
        b'(' => {
            *i += 1;
            if *i + 1 < b.len() && b[*i] == b'?' && b[*i + 1] == b':' {
                *i += 2;
            }
            let inner = parse_alt(b, i)?;
            if *i >= b.len() || b[*i] != b')' {
                return None;
            }
            *i += 1;
            Some(inner)
        }
        b'[' => parse_char_class(b, i),
        b'\\' => parse_escape(b, i),
        c => {
            *i += 1;
            Some(ReNode::Lit(c))
        }
    }
}

fn set_bit(bits: &mut [u64; 2], c: u8) {
    if c < 128 {
        bits[(c / 64) as usize] |= 1u64 << (c % 64);
    }
}

fn parse_escape(b: &[u8], i: &mut usize) -> Option<ReNode> {
    *i += 1;
    if *i >= b.len() {
        return None;
    }
    let c = b[*i];
    *i += 1;
    match c {
        b'A' => Some(ReNode::StartAnchor),
        b'z' | b'Z' => Some(ReNode::EndAnchor),
        b'd' | b'D' => {
            let mut bits = [0u64; 2];
            for ch in b'0'..=b'9' {
                set_bit(&mut bits, ch);
            }
            Some(ReNode::Class {
                negated: c == b'D',
                bits,
            })
        }
        b'w' | b'W' => {
            let mut bits = [0u64; 2];
            for ch in b'a'..=b'z' {
                set_bit(&mut bits, ch);
            }
            for ch in b'A'..=b'Z' {
                set_bit(&mut bits, ch);
            }
            for ch in b'0'..=b'9' {
                set_bit(&mut bits, ch);
            }
            set_bit(&mut bits, b'_');
            Some(ReNode::Class {
                negated: c == b'W',
                bits,
            })
        }
        b's' | b'S' => {
            let mut bits = [0u64; 2];
            for ch in [b' ', b'\t', b'\n', b'\r', 0x0b, 0x0c] {
                set_bit(&mut bits, ch);
            }
            Some(ReNode::Class {
                negated: c == b'S',
                bits,
            })
        }
        b'x' if *i + 1 < b.len() => {
            let hex = std::str::from_utf8(&b[*i..*i + 2]).ok()?;
            let val = u8::from_str_radix(hex, 16).ok()?;
            *i += 2;
            Some(ReNode::Lit(val))
        }
        b'n' => Some(ReNode::Lit(b'\n')),
        b'r' => Some(ReNode::Lit(b'\r')),
        b't' => Some(ReNode::Lit(b'\t')),
        other => Some(ReNode::Lit(other)),
    }
}

fn parse_char_class(b: &[u8], i: &mut usize) -> Option<ReNode> {
    *i += 1;
    let negated = if *i < b.len() && b[*i] == b'^' {
        *i += 1;
        true
    } else {
        false
    };
    let mut bits = [0u64; 2];
    let mut prev: Option<u8> = None;
    while *i < b.len() && b[*i] != b']' {
        if b[*i] == b'-' && prev.is_some() && *i + 1 < b.len() && b[*i + 1] != b']' {
            *i += 1;
            let lo = prev?;
            let hi = read_class_byte(b, i)?;
            for ch in lo..=hi {
                set_bit(&mut bits, ch);
            }
            prev = None;
            continue;
        }
        if b[*i] == b'\\' && *i + 1 < b.len() && matches!(b[*i + 1], b'd' | b'w' | b's') {
            if let Some(ReNode::Class { bits: cb, .. }) = parse_escape(b, i) {
                bits[0] |= cb[0];
                bits[1] |= cb[1];
            }
            prev = None;
            continue;
        }
        let ch = read_class_byte(b, i)?;
        set_bit(&mut bits, ch);
        prev = Some(ch);
    }
    if *i >= b.len() || b[*i] != b']' {
        return None;
    }
    *i += 1;
    Some(ReNode::Class { negated, bits })
}

fn read_class_byte(b: &[u8], i: &mut usize) -> Option<u8> {
    if b[*i] == b'\\' && *i + 1 < b.len() {
        *i += 1;
        let c = b[*i];
        *i += 1;
        match c {
            b'x' if *i + 1 < b.len() => {
                let hex = std::str::from_utf8(&b[*i..*i + 2]).ok()?;
                let v = u8::from_str_radix(hex, 16).ok()?;
                *i += 2;
                Some(v)
            }
            b'n' => Some(b'\n'),
            b'r' => Some(b'\r'),
            b't' => Some(b'\t'),
            other => Some(other),
        }
    } else {
        let c = b[*i];
        *i += 1;
        Some(c)
    }
}
