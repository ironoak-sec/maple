//! C/C++ preprocessor `#ifdef/#else/#elif/#endif` branch-group indexing.
//!
//! Enables machine `M` to enforce **mutual exclusivity** of conditional
//! compilation branches (e.g., `#ifdef TSRM_WIN32 ... #else ... #endif`)
//! without needing a full C preprocessor or Clang invocation.

/// Active preprocessor branch constraint on a single source line: `(block_id, arm_id)`.
pub type PpConstraint = (u32, u32);

/// Computes the stack of active `#ifdef/#else/#elif` branch constraints for every 1-based line.
pub fn compute_pp_branches(language: &str, source: &str) -> Vec<Vec<PpConstraint>> {
    if !matches!(language, "c" | "cpp") {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut stack: Vec<(u32, u32)> = Vec::new();
    let mut next_block: u32 = 1;

    for raw_line in source.lines() {
        let trimmed = raw_line.trim_start();
        if let Some(after_hash) = trimmed.strip_prefix('#') {
            let dir = after_hash
                .trim_start()
                .split(|c: char| c.is_ascii_whitespace() || c == '(')
                .next()
                .unwrap_or("");
            match dir {
                "if" | "ifdef" | "ifndef" => {
                    let bid = next_block;
                    next_block += 1;
                    stack.push((bid, 0));
                }
                "elif" | "else" => {
                    if let Some(top) = stack.last_mut() {
                        top.1 += 1;
                    }
                }
                "endif" => {
                    stack.pop();
                }
                _ => {}
            }
        }
        out.push(stack.clone());
    }
    out
}

/// Returns true iff `line_constraints` conflicts with any already-committed `#ifdef` arm on `pi`.
pub fn pp_conflicts(
    committed: &std::collections::HashMap<u32, u32>,
    line_constraints: &[PpConstraint],
) -> bool {
    line_constraints
        .iter()
        .any(|(bid, arm)| committed.get(bid).is_some_and(|&prev| prev != *arm))
}

/// Commits `line_constraints` into the path's active `#ifdef` arm map.
pub fn pp_commit(
    committed: &mut std::collections::HashMap<u32, u32>,
    line_constraints: &[PpConstraint],
) {
    for &(bid, arm) in line_constraints {
        committed.entry(bid).or_insert(arm);
    }
}
