//! Difference-Bound Matrix (DBM) Bellman-Ford negative-cycle proof extraction
//! and unary interval tightening.

use std::collections::HashMap;

use super::linear::LiaSystem;
use super::types::SmtVar;

/// Maximum variables admitted to Bellman-Ford DBM analysis.
const MAX_DBM_VARS: usize = 64;
/// Maximum edges admitted to Bellman-Ford DBM analysis.
const MAX_DBM_EDGES: usize = 512;

impl LiaSystem {
    /// Runs Bellman-Ford on all difference constraints `u - v <= w` and unary bounds.
    ///
    /// Negative cycles are **explicitly extracted and checked** via checked arithmetic
    /// before declaring `Err(Unsat)` so overflow can never cause a false UNSAT.
    pub(super) fn run_dbm_bellman_ford(&mut self) -> Result<bool, String> {
        // Collect variables participating in difference constraints `x - y <= w`.
        let mut dbm_var_to_idx: HashMap<SmtVar, usize> = HashMap::new();
        let mut dbm_idx_to_var: Vec<SmtVar> = Vec::new();
        // Node 0 is the sentinel zero vertex; variable vertices are 1..=k.
        let mut edges: Vec<(usize, usize, i128)> = Vec::new();

        for le in &self.le_ineqs {
            if le.terms.len() != 2 {
                continue;
            }
            let mut it = le.terms.iter();
            let (v1, &c1) = it.next().expect("len == 2");
            let (v2, &c2) = it.next().expect("len == 2");
            let (pos_var, neg_var) = if c1 == 1 && c2 == -1 {
                (v1, v2)
            } else if c1 == -1 && c2 == 1 {
                (v2, v1)
            } else {
                continue;
            };

            let get_or_add = |var: &SmtVar,
                              map: &mut HashMap<SmtVar, usize>,
                              vec: &mut Vec<SmtVar>|
             -> Option<usize> {
                if let Some(&idx) = map.get(var) {
                    return Some(idx);
                }
                if vec.len() >= MAX_DBM_VARS {
                    return None;
                }
                let idx = vec.len() + 1;
                vec.push(var.clone());
                map.insert(var.clone(), idx);
                Some(idx)
            };

            let Some(u) = get_or_add(pos_var, &mut dbm_var_to_idx, &mut dbm_idx_to_var) else {
                continue;
            };
            let Some(v) = get_or_add(neg_var, &mut dbm_var_to_idx, &mut dbm_idx_to_var) else {
                continue;
            };
            // `pos_var - neg_var <= w` => directed edge `neg_var -> pos_var` with weight `w`.
            if edges.len() < MAX_DBM_EDGES {
                edges.push((v, u, le.rhs));
            }
        }

        if edges.is_empty() {
            return Ok(false);
        }

        // Add sentinel unary bound edges for participating DBM variables.
        for (i, var) in dbm_idx_to_var.iter().enumerate() {
            let node = i + 1;
            let b = self.bounds.get(var).copied().unwrap_or_default();
            if let Some(hi) = b.hi
                && edges.len() < MAX_DBM_EDGES
            {
                // `var - 0 <= hi` => edge `0 -> node` weight `hi`.
                edges.push((0, node, hi));
            }
            if let Some(lo) = b.lo
                && let Some(neg_lo) = lo.checked_neg()
                && edges.len() < MAX_DBM_EDGES
            {
                // `0 - var <= -lo` => edge `node -> 0` weight `-lo`.
                edges.push((node, 0, neg_lo));
            }
        }

        let n = dbm_idx_to_var.len() + 1;

        // 1. All-nodes-at-0 Bellman-Ford for negative-cycle detection.
        let mut dist = vec![0_i128; n];
        let mut pred: Vec<Option<(usize, i128)>> = vec![None; n];
        let mut relaxed_node = None;

        for iter in 0..n {
            let mut any = false;
            for &(from, to, w) in &edges {
                if let Some(cand) = dist[from].checked_add(w)
                    && cand < dist[to]
                {
                    dist[to] = cand;
                    pred[to] = Some((from, w));
                    any = true;
                    if iter == n - 1 {
                        relaxed_node = Some(to);
                    }
                }
            }
            if !any {
                break;
            }
        }

        // Explicitly extract and verify the negative cycle before returning UNSAT.
        if let Some(mut cur) = relaxed_node {
            // Walk back `n` steps to guarantee we are inside the cycle.
            let mut valid = true;
            for _ in 0..n {
                if let Some((p, _)) = pred[cur] {
                    cur = p;
                } else {
                    valid = false;
                    break;
                }
            }
            if valid {
                let start = cur;
                let mut cycle_sum: i128 = 0;
                let mut cycle_ok = true;
                for step in 0..=n {
                    let Some((p, w)) = pred[cur] else {
                        cycle_ok = false;
                        break;
                    };
                    let Some(next_sum) = cycle_sum.checked_add(w) else {
                        cycle_ok = false;
                        break;
                    };
                    cycle_sum = next_sum;
                    cur = p;
                    if cur == start {
                        if cycle_sum < 0 {
                            return Err(format!(
                                "DBM negative cycle detected (length {}, weight {cycle_sum})",
                                step + 1
                            ));
                        }
                        break;
                    }
                }
                let _ = cycle_ok;
            }
        }

        // 2. Forward Bellman-Ford from sentinel `0` to tighten upper bounds (`var <= dist[var]`).
        let mut changed = false;
        let mut fwd: Vec<Option<i128>> = vec![None; n];
        fwd[0] = Some(0);
        for _ in 0..(n - 1) {
            let mut any = false;
            for &(from, to, w) in &edges {
                if let Some(d_from) = fwd[from]
                    && let Some(cand) = d_from.checked_add(w)
                    && fwd[to].is_none_or(|d_to| cand < d_to)
                {
                    fwd[to] = Some(cand);
                    any = true;
                }
            }
            if !any {
                break;
            }
        }
        for (i, var) in dbm_idx_to_var.iter().enumerate() {
            if let Some(hi) = fwd[i + 1] {
                let entry = self.bounds.entry(var.clone()).or_default();
                if entry
                    .tighten_hi(hi)
                    .map_err(|()| format!("DBM upper bound emptied domain of `{}`", var.0))?
                {
                    changed = true;
                }
            }
        }

        // 3. Reversed-edge Bellman-Ford from sentinel `0` to tighten lower bounds (`-var <= rev[var]`).
        let mut rev: Vec<Option<i128>> = vec![None; n];
        rev[0] = Some(0);
        for _ in 0..(n - 1) {
            let mut any = false;
            for &(from, to, w) in &edges {
                // Reversed edge: `to -> from` with weight `w`.
                if let Some(d_to) = rev[to]
                    && let Some(cand) = d_to.checked_add(w)
                    && rev[from].is_none_or(|d_from| cand < d_from)
                {
                    rev[from] = Some(cand);
                    any = true;
                }
            }
            if !any {
                break;
            }
        }
        for (i, var) in dbm_idx_to_var.iter().enumerate() {
            if let Some(neg_lo) = rev[i + 1]
                && let Some(lo) = neg_lo.checked_neg()
            {
                let entry = self.bounds.entry(var.clone()).or_default();
                if entry
                    .tighten_lo(lo)
                    .map_err(|()| format!("DBM lower bound emptied domain of `{}`", var.0))?
                {
                    changed = true;
                }
            }
        }

        Ok(changed)
    }
}
