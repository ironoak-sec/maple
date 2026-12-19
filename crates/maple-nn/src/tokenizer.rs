#![forbid(unsafe_code)]

use std::collections::HashMap;

use crate::format::{ModelConfig, TokenizerBlob};

#[derive(Debug, Clone)]
pub struct BpeTokenizer {
    vocab: HashMap<String, u32>,
    merges: HashMap<(String, String), usize>,
    byte_to_char: [char; 256],
    bos_id: u32,
    eos_id: u32,
    unk_id: u32,
}

impl BpeTokenizer {
    pub fn from_blob(blob: &TokenizerBlob, config: &ModelConfig) -> Self {
        let mut vocab = HashMap::with_capacity(blob.vocab.len());
        for (idx, token) in blob.vocab.iter().enumerate() {
            vocab.entry(token.clone()).or_insert(idx as u32);
        }
        let mut merges = HashMap::with_capacity(blob.merges.len());
        for (rank, pair) in blob.merges.iter().enumerate() {
            merges.entry(pair.clone()).or_insert(rank);
        }
        Self {
            vocab,
            merges,
            byte_to_char: build_gpt2_byte_to_unicode(),
            bos_id: config.bos_id,
            eos_id: config.eos_id,
            unk_id: config.unk_id,
        }
    }

    pub fn encode(&self, text: &str, max_seq_len: usize) -> Vec<u32> {
        if max_seq_len == 0 {
            return Vec::new();
        }
        if max_seq_len == 1 {
            return vec![self.bos_id];
        }
        let inner_cap = max_seq_len - 2;
        let mut ids = Vec::with_capacity(inner_cap.min(64) + 2);
        ids.push(self.bos_id);

        if !text.is_empty() && inner_cap > 0 {
            for pretok in split_gpt2_pretokens(text) {
                let mut encoded = String::with_capacity(pretok.len() * 2);
                for &b in pretok.as_bytes() {
                    encoded.push(self.byte_to_char[b as usize]);
                }
                for piece in self.bpe(&encoded) {
                    if ids.len() > inner_cap {
                        break;
                    }
                    let id = self.vocab.get(&piece).copied().unwrap_or(self.unk_id);
                    ids.push(id);
                }
                if ids.len() > inner_cap {
                    break;
                }
            }
        }

        ids.push(self.eos_id);
        ids
    }

    fn bpe(&self, token: &str) -> Vec<String> {
        let mut word: Vec<String> = token.chars().map(|c| c.to_string()).collect();
        if word.len() <= 1 || self.merges.is_empty() {
            return word;
        }
        loop {
            let mut best_rank = usize::MAX;
            let mut best_pair: Option<(String, String)> = None;
            for pair in word.windows(2) {
                let key = (pair[0].clone(), pair[1].clone());
                if let Some(&rank) = self.merges.get(&key)
                    && rank < best_rank
                {
                    best_rank = rank;
                    best_pair = Some(key);
                }
            }
            let Some((first, second)) = best_pair else {
                break;
            };
            let mut next = Vec::with_capacity(word.len());
            let mut i = 0;
            while i < word.len() {
                if i + 1 < word.len() && word[i] == first && word[i + 1] == second {
                    let mut merged = String::with_capacity(first.len() + second.len());
                    merged.push_str(&first);
                    merged.push_str(&second);
                    next.push(merged);
                    i += 2;
                } else {
                    next.push(word[i].clone());
                    i += 1;
                }
            }
            word = next;
            if word.len() <= 1 {
                break;
            }
        }
        word
    }
}

/// Exact OpenAI GPT-2 / RoBERTa / UniXcoder byte-to-unicode mapping.
pub fn build_gpt2_byte_to_unicode() -> [char; 256] {
    let mut table = ['\0'; 256];
    let mut extra: u32 = 256;
    for b in 0u16..=255 {
        let is_direct = (b'!' as u16..=b'~' as u16).contains(&b)
            || (0xA1..=0xAC).contains(&b)
            || (0xAE..=0xFF).contains(&b);
        let cp = if is_direct {
            u32::from(b)
        } else {
            let next = extra;
            extra += 1;
            next
        };
        table[b as usize] = char::from_u32(cp).expect("valid unicode scalar in GPT-2 table");
    }
    table
}

/// Pure-Rust scanner approximating GPT-2 pre-tokenization:
/// `'s|'t|'re|'ve|'m|'ll|'d| ?\p{L}+| ?\p{N}+| ?[^\s\p{L}\p{N}]+|\s+(?!\S)|\s+`
fn split_gpt2_pretokens(text: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let bytes = text.as_bytes();
    let mut i = 0;

    while i < text.len() {
        let rest = &text[i..];

        // Contractions ('s, 't, 're, 've, 'm, 'll, 'd)
        if rest.starts_with('\'') {
            let contraction = ["'re", "'ve", "'ll", "'s", "'t", "'m", "'d"]
                .into_iter()
                .find(|c| rest.starts_with(c));
            if let Some(c) = contraction {
                out.push(&text[i..i + c.len()]);
                i += c.len();
                continue;
            }
        }

        let mut chars = rest.char_indices();
        let Some((_, first)) = chars.next() else {
            break;
        };

        // Optional leading ASCII space attached to letter/number/punctuation run.
        if first == ' '
            && let Some((after_space_off, second)) = chars.next()
            && !second.is_whitespace()
        {
            let run_end = if second.is_alphabetic() {
                scan_while(rest, after_space_off, char::is_alphabetic)
            } else if second.is_numeric() {
                scan_while(rest, after_space_off, char::is_numeric)
            } else {
                scan_while(rest, after_space_off, is_punct_or_sym)
            };
            out.push(&text[i..i + run_end]);
            i += run_end;
            continue;
        }

        if first.is_alphabetic() {
            let end = scan_while(rest, first.len_utf8(), char::is_alphabetic);
            out.push(&text[i..i + end]);
            i += end;
        } else if first.is_numeric() {
            let end = scan_while(rest, first.len_utf8(), char::is_numeric);
            out.push(&text[i..i + end]);
            i += end;
        } else if first.is_whitespace() {
            let ws_end = scan_while(rest, first.len_utf8(), char::is_whitespace);
            // Match \s+(?!\S): if followed by non-whitespace and > 1 whitespace char,
            // leave the last whitespace char to attach to the next token.
            if ws_end < rest.len() && i + ws_end < bytes.len() {
                let slice = &rest[..ws_end];
                if let Some((last_idx, _)) = slice.char_indices().next_back()
                    && last_idx > 0
                {
                    out.push(&text[i..i + last_idx]);
                    i += last_idx;
                    continue;
                }
            }
            out.push(&text[i..i + ws_end]);
            i += ws_end;
        } else {
            let end = scan_while(rest, first.len_utf8(), is_punct_or_sym);
            out.push(&text[i..i + end]);
            i += end;
        }
    }

    out
}

fn is_punct_or_sym(c: char) -> bool {
    !c.is_whitespace() && !c.is_alphabetic() && !c.is_numeric()
}

fn scan_while(s: &str, start: usize, pred: fn(char) -> bool) -> usize {
    let mut end = start;
    for (rel, ch) in s[start..].char_indices() {
        if pred(ch) {
            end = start + rel + ch.len_utf8();
        } else {
            break;
        }
    }
    end
}
