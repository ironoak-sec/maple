//! Host-Embedded Polyglot Document-Context Lifting (Primitive C).
//!
//! When server-side scripts (e.g., PHP `<?php ... ?>` / `<?= ... ?>`) are embedded inside
//! a host HTML5 document, single-language analysis sees identical script ASTs regardless of
//! whether `echo $x;` executes inside `<body>`, `<script>`, `<style>`, `<!-- ... -->`,
//! `<a href="...">`, `<div title='...'>`, or an unquoted attribute `<div class=...>`.
//!
//! This module implements a deterministic WHATWG HTML5 host-document context state machine
//! over the raw file source outside server-script tags, mapping every embedded script byte
//! range to its exact enclosing HTML5 syntactic slot so `maple-verify`'s Differential
//! HTML/JS AST Prover can formally prove or refute XSS for every sink in context.

/// Exact WHATWG HTML5 syntactic context at an embedded script insertion point.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HtmlHostContext {
    /// Normal HTML text content (e.g. `<body>...</body>`, `<div>...</div>`).
    DataText,
    /// Executable JavaScript block (`<script ...>...</script>`).
    RawScript,
    /// CSS block (`<style ...>...</style>`).
    RawStyle,
    /// HTML comment (`<!-- ... -->`).
    HtmlComment,
    /// Inside an HTML start tag name (`<<?php ... ?>>`).
    TagName,
    /// Inside an HTML start tag outside attribute values (`<div <?php ... ?>>`).
    TagOpen { tag: String },
    /// Inside an HTML attribute value (`<a href="<?php ... ?>">`, `<div class=<?php ... ?>>`).
    TagAttr {
        tag: String,
        attr: String,
        quote: Option<char>,
    },
}

impl HtmlHostContext {
    /// Wraps a script-emitted template `inner` (containing `__MAPLE_H0__` etc.) in a minimal,
    /// syntactically exact HTML5 host wrapper preserving the enclosing syntactic slot for
    /// `maple_verify::prove_differential_ast(EmbeddedLang::Html, ...)`.
    pub fn wrap_template(&self, inner: &str) -> String {
        match self {
            Self::DataText => format!("<div>{inner}</div>"),
            Self::RawScript => format!("<script>{inner}</script>"),
            Self::RawStyle => format!("<style>{inner}</style>"),
            Self::HtmlComment => format!("<!-- {inner} -->"),
            Self::TagName => format!("<{inner}>"),
            Self::TagOpen { tag } => format!("<{tag} {inner}>"),
            Self::TagAttr {
                tag,
                attr,
                quote: Some('"'),
            } => format!("<{tag} {attr}=\"{inner}\">"),
            Self::TagAttr {
                tag,
                attr,
                quote: Some('\''),
            } => format!("<{tag} {attr}='{inner}'>"),
            Self::TagAttr {
                tag,
                attr,
                quote: None,
            } => format!("<{tag} {attr}={inner}>"),
            Self::TagAttr {
                tag,
                attr,
                quote: Some(q),
            } => format!("<{tag} {attr}={q}{inner}{q}>"),
        }
    }
}

/// Sorted byte-range index mapping each embedded PHP block `[start, end)` to its enclosing
/// HTML5 host context.
#[derive(Clone, Debug, Default)]
pub struct HtmlHostContextMap {
    blocks: Vec<(u32, u32, HtmlHostContext)>,
    has_html_markup: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum LexState {
    Data,
    RawScript,
    RawStyle,
    Comment,
    TagName,
    BeforeAttrName,
    AttrName,
    AfterAttrName,
    BeforeAttrValue,
    AttrValueDouble,
    AttrValueSingle,
    AttrValueUnquoted,
}

fn finish_tag(tag: &str, is_end_tag: bool, self_closing: bool) -> LexState {
    if !is_end_tag && !self_closing {
        if tag == "script" {
            return LexState::RawScript;
        }
        if tag == "style" {
            return LexState::RawStyle;
        }
    }
    LexState::Data
}

impl HtmlHostContextMap {
    /// Parses a PHP-in-HTML source document into an [`HtmlHostContextMap`].
    /// Returns `None` if the file contains no HTML host markup outside PHP tags.
    pub fn parse_php(source: &str) -> Option<Self> {
        let bytes = source.as_bytes();
        let n = bytes.len();
        if n < 5 {
            return None;
        }

        let mut state = LexState::Data;
        let mut cur_tag = String::new();
        let mut cur_attr = String::new();
        let mut is_end_tag = false;
        let mut has_html_markup = false;
        let mut blocks: Vec<(u32, u32, HtmlHostContext)> = Vec::new();

        let mut i = 0usize;
        while i < n {
            // Detect embedded PHP open tag: `<?php`, `<?=`, or short `<?` (excluding `<?xml`)
            if bytes[i] == b'<'
                && i + 1 < n
                && bytes[i + 1] == b'?'
                && !starts_with_ignore_ascii_case(&bytes[i..], b"<?xml")
            {
                let blk_start = i as u32;
                let ctx = match state {
                    LexState::Data => HtmlHostContext::DataText,
                    LexState::RawScript => HtmlHostContext::RawScript,
                    LexState::RawStyle => HtmlHostContext::RawStyle,
                    LexState::Comment => HtmlHostContext::HtmlComment,
                    LexState::TagName if cur_tag.is_empty() => HtmlHostContext::TagName,
                    LexState::TagName
                    | LexState::BeforeAttrName
                    | LexState::AttrName
                    | LexState::AfterAttrName => HtmlHostContext::TagOpen {
                        tag: if cur_tag.is_empty() {
                            "div".to_string()
                        } else {
                            cur_tag.clone()
                        },
                    },
                    LexState::BeforeAttrValue | LexState::AttrValueUnquoted => {
                        HtmlHostContext::TagAttr {
                            tag: if cur_tag.is_empty() {
                                "div".to_string()
                            } else {
                                cur_tag.clone()
                            },
                            attr: if cur_attr.is_empty() {
                                "data-x".to_string()
                            } else {
                                cur_attr.clone()
                            },
                            quote: None,
                        }
                    }
                    LexState::AttrValueDouble => HtmlHostContext::TagAttr {
                        tag: if cur_tag.is_empty() {
                            "div".to_string()
                        } else {
                            cur_tag.clone()
                        },
                        attr: if cur_attr.is_empty() {
                            "data-x".to_string()
                        } else {
                            cur_attr.clone()
                        },
                        quote: Some('"'),
                    },
                    LexState::AttrValueSingle => HtmlHostContext::TagAttr {
                        tag: if cur_tag.is_empty() {
                            "div".to_string()
                        } else {
                            cur_tag.clone()
                        },
                        attr: if cur_attr.is_empty() {
                            "data-x".to_string()
                        } else {
                            cur_attr.clone()
                        },
                        quote: Some('\''),
                    },
                };

                // Skip over PHP block respecting PHP string literals & comments
                i += 2;
                let mut in_sq = false;
                let mut in_dq = false;
                let mut in_line_cmt = false;
                let mut in_blk_cmt = false;
                while i < n {
                    let b = bytes[i];
                    if in_line_cmt {
                        if b == b'\n' {
                            in_line_cmt = false;
                        } else if b == b'?' && i + 1 < n && bytes[i + 1] == b'>' {
                            i += 2;
                            break;
                        }
                        i += 1;
                        continue;
                    }
                    if in_blk_cmt {
                        if b == b'*' && i + 1 < n && bytes[i + 1] == b'/' {
                            in_blk_cmt = false;
                            i += 2;
                        } else {
                            i += 1;
                        }
                        continue;
                    }
                    if in_sq {
                        if b == b'\\' && i + 1 < n {
                            i += 2;
                            continue;
                        }
                        if b == b'\'' {
                            in_sq = false;
                        }
                        i += 1;
                        continue;
                    }
                    if in_dq {
                        if b == b'\\' && i + 1 < n {
                            i += 2;
                            continue;
                        }
                        if b == b'"' {
                            in_dq = false;
                        }
                        i += 1;
                        continue;
                    }
                    if b == b'\'' {
                        in_sq = true;
                        i += 1;
                    } else if b == b'"' {
                        in_dq = true;
                        i += 1;
                    } else if b == b'/' && i + 1 < n && bytes[i + 1] == b'/' {
                        in_line_cmt = true;
                        i += 2;
                    } else if b == b'/' && i + 1 < n && bytes[i + 1] == b'*' {
                        in_blk_cmt = true;
                        i += 2;
                    } else if b == b'?' && i + 1 < n && bytes[i + 1] == b'>' {
                        i += 2;
                        break;
                    } else {
                        i += 1;
                    }
                }
                let blk_end = i as u32;
                blocks.push((blk_start, blk_end, ctx));
                continue;
            }

            let b = bytes[i];
            match state {
                LexState::Data => {
                    if b == b'<' {
                        if starts_with_ignore_ascii_case(&bytes[i..], b"<!--") {
                            has_html_markup = true;
                            state = LexState::Comment;
                            i += 4;
                            continue;
                        }
                        if i + 1 < n && bytes[i + 1] == b'!' {
                            // `<!DOCTYPE ...>`
                            has_html_markup = true;
                            i += 2;
                            while i < n && bytes[i] != b'>' {
                                i += 1;
                            }
                            if i < n {
                                i += 1;
                            }
                            continue;
                        }
                        if i + 1 < n
                            && (bytes[i + 1].is_ascii_alphabetic()
                                || bytes[i + 1] == b'/'
                                || (bytes[i + 1] == b'<' && i + 2 < n && bytes[i + 2] == b'?'))
                        {
                            has_html_markup = true;
                            is_end_tag = bytes[i + 1] == b'/';
                            cur_tag.clear();
                            cur_attr.clear();
                            state = LexState::TagName;
                            i += if is_end_tag { 2 } else { 1 };
                            continue;
                        }
                    }
                    i += 1;
                }
                LexState::Comment => {
                    if b == b'-' && i + 2 < n && bytes[i + 1] == b'-' && bytes[i + 2] == b'>' {
                        state = LexState::Data;
                        i += 3;
                    } else {
                        i += 1;
                    }
                }
                LexState::RawScript => {
                    if b == b'<' && starts_with_ignore_ascii_case(&bytes[i..], b"</script") {
                        state = LexState::Data;
                        i += 8;
                        while i < n && bytes[i] != b'>' {
                            i += 1;
                        }
                        if i < n {
                            i += 1;
                        }
                    } else {
                        i += 1;
                    }
                }
                LexState::RawStyle => {
                    if b == b'<' && starts_with_ignore_ascii_case(&bytes[i..], b"</style") {
                        state = LexState::Data;
                        i += 7;
                        while i < n && bytes[i] != b'>' {
                            i += 1;
                        }
                        if i < n {
                            i += 1;
                        }
                    } else {
                        i += 1;
                    }
                }
                LexState::TagName => {
                    if b.is_ascii_alphanumeric() || b == b'-' || b == b':' {
                        cur_tag.push((b as char).to_ascii_lowercase());
                        i += 1;
                    } else if b == b'>' {
                        let self_closing = i > 0 && bytes[i - 1] == b'/';
                        state = finish_tag(&cur_tag, is_end_tag, self_closing);
                        i += 1;
                    } else if b == b'/' {
                        i += 1;
                    } else if b.is_ascii_whitespace() {
                        state = LexState::BeforeAttrName;
                        i += 1;
                    } else {
                        state = LexState::Data;
                        i += 1;
                    }
                }
                LexState::BeforeAttrName => {
                    if b.is_ascii_whitespace() || b == b'/' {
                        i += 1;
                    } else if b == b'>' {
                        let self_closing = i > 0 && bytes[i - 1] == b'/';
                        state = finish_tag(&cur_tag, is_end_tag, self_closing);
                        i += 1;
                    } else {
                        cur_attr.clear();
                        cur_attr.push((b as char).to_ascii_lowercase());
                        state = LexState::AttrName;
                        i += 1;
                    }
                }
                LexState::AttrName => {
                    if b == b'=' {
                        state = LexState::BeforeAttrValue;
                        i += 1;
                    } else if b.is_ascii_whitespace() {
                        state = LexState::AfterAttrName;
                        i += 1;
                    } else if b == b'>' {
                        let self_closing = i > 0 && bytes[i - 1] == b'/';
                        state = finish_tag(&cur_tag, is_end_tag, self_closing);
                        i += 1;
                    } else if b == b'/' {
                        state = LexState::BeforeAttrName;
                        i += 1;
                    } else {
                        cur_attr.push((b as char).to_ascii_lowercase());
                        i += 1;
                    }
                }
                LexState::AfterAttrName => {
                    if b.is_ascii_whitespace() {
                        i += 1;
                    } else if b == b'=' {
                        state = LexState::BeforeAttrValue;
                        i += 1;
                    } else if b == b'>' {
                        let self_closing = i > 0 && bytes[i - 1] == b'/';
                        state = finish_tag(&cur_tag, is_end_tag, self_closing);
                        i += 1;
                    } else {
                        cur_attr.clear();
                        cur_attr.push((b as char).to_ascii_lowercase());
                        state = LexState::AttrName;
                        i += 1;
                    }
                }
                LexState::BeforeAttrValue => {
                    if b.is_ascii_whitespace() {
                        i += 1;
                    } else if b == b'"' {
                        state = LexState::AttrValueDouble;
                        i += 1;
                    } else if b == b'\'' {
                        state = LexState::AttrValueSingle;
                        i += 1;
                    } else if b == b'>' {
                        state = finish_tag(&cur_tag, is_end_tag, false);
                        i += 1;
                    } else {
                        state = LexState::AttrValueUnquoted;
                        i += 1;
                    }
                }
                LexState::AttrValueDouble => {
                    if b == b'"' {
                        state = LexState::BeforeAttrName;
                    }
                    i += 1;
                }
                LexState::AttrValueSingle => {
                    if b == b'\'' {
                        state = LexState::BeforeAttrName;
                    }
                    i += 1;
                }
                LexState::AttrValueUnquoted => {
                    if b.is_ascii_whitespace() {
                        state = LexState::BeforeAttrName;
                        i += 1;
                    } else if b == b'>' {
                        state = finish_tag(&cur_tag, is_end_tag, false);
                        i += 1;
                    } else {
                        i += 1;
                    }
                }
            }
        }

        if !has_html_markup || blocks.is_empty() {
            return None;
        }
        Some(Self {
            blocks,
            has_html_markup,
        })
    }

    /// Returns the exact HTML5 host context enclosing byte offset `byte_pos`, if any.
    pub fn context_at(&self, byte_pos: u32) -> Option<&HtmlHostContext> {
        if !self.has_html_markup {
            return None;
        }
        let idx = self.blocks.partition_point(|&(s, _, _)| s <= byte_pos);
        if idx == 0 {
            return None;
        }
        let (s, e, ref ctx) = self.blocks[idx - 1];
        if byte_pos >= s && byte_pos < e {
            Some(ctx)
        } else {
            None
        }
    }
}

fn starts_with_ignore_ascii_case(haystack: &[u8], needle: &[u8]) -> bool {
    haystack.len() >= needle.len() && haystack[..needle.len()].eq_ignore_ascii_case(needle)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn html5_host_context_lifts_script_style_attr_and_body() {
        let src = r#"<!DOCTYPE html>
<html>
<head>
<script>
<?php echo $js; ?>
</script>
<style>
<?php echo $css; ?>
</style>
</head>
<body>
<a href="<?php echo $href; ?>">link</a>
<div title='<?php echo $sq; ?>' class=<?php echo $unq; ?>>
<?php echo $body; ?>
</div>
<!-- <?php echo $cmt; ?> -->
</body>
</html>"#;
        let map = HtmlHostContextMap::parse_php(src).expect("must detect HTML host");

        let pos = |needle: &str| src.find(needle).unwrap() as u32;
        assert_eq!(
            map.context_at(pos("echo $js")),
            Some(&HtmlHostContext::RawScript)
        );
        assert_eq!(
            map.context_at(pos("echo $css")),
            Some(&HtmlHostContext::RawStyle)
        );
        assert_eq!(
            map.context_at(pos("echo $href")),
            Some(&HtmlHostContext::TagAttr {
                tag: "a".into(),
                attr: "href".into(),
                quote: Some('"'),
            })
        );
        assert_eq!(
            map.context_at(pos("echo $sq")),
            Some(&HtmlHostContext::TagAttr {
                tag: "div".into(),
                attr: "title".into(),
                quote: Some('\''),
            })
        );
        assert_eq!(
            map.context_at(pos("echo $unq")),
            Some(&HtmlHostContext::TagAttr {
                tag: "div".into(),
                attr: "class".into(),
                quote: None,
            })
        );
        assert_eq!(
            map.context_at(pos("echo $body")),
            Some(&HtmlHostContext::DataText)
        );
        assert_eq!(
            map.context_at(pos("echo $cmt")),
            Some(&HtmlHostContext::HtmlComment)
        );

        assert_eq!(
            HtmlHostContext::RawScript.wrap_template("__MAPLE_H0__"),
            "<script>__MAPLE_H0__</script>"
        );
    }

    #[test]
    fn pure_php_without_html_host_returns_none() {
        let src = "<?php\n$x = $_GET['id'];\necho $x;\n?>";
        assert!(HtmlHostContextMap::parse_php(src).is_none());
    }
}
