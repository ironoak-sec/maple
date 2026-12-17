//! Top-level SMT conjunction orchestrator and EUF Union-Find closure.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::linear::LiaSystem;
use super::string::StrClassInfo;
use super::synthesis::SynthesisCtx;
use super::types::{LinearExpr, SmtAtom, SmtModel, SmtResult, SmtVar};

/// Solves a conjunction of [`SmtAtom`] constraints.
pub fn solve_conjunction(atoms: &[SmtAtom]) -> SmtResult {
    if atoms.is_empty() {
        return SmtResult::Sat(SmtModel::default());
    }

    // -------------------------------------------------------------------------
    // Phase 1: EUF / Boolean / Aliasing / Nullability Closure
    // -------------------------------------------------------------------------
    let mut bools: HashMap<String, bool> = HashMap::new();
    let mut uf = UnionFind::default();
    let mut str_vars: BTreeSet<SmtVar> = BTreeSet::new();
    let mut alias_vars: BTreeSet<SmtVar> = BTreeSet::new();
    let mut raw_nulls: Vec<(SmtVar, bool)> = Vec::new();
    let mut raw_not_alias: Vec<(SmtVar, SmtVar)> = Vec::new();
    let mut raw_str_var_ne: Vec<(SmtVar, SmtVar)> = Vec::new();
    let mut lin_vars: BTreeSet<SmtVar> = BTreeSet::new();

    for atom in atoms {
        match atom {
            SmtAtom::BoolPred { key, val } => {
                if let Some(&prev) = bools.get(key) {
                    if prev != *val {
                        return SmtResult::Unsat(format!(
                            "boolean contradiction on predicate `{key}`"
                        ));
                    }
                } else {
                    bools.insert(key.clone(), *val);
                }
            }
            SmtAtom::VarAlias { a, b } => {
                uf.union(a, b);
                alias_vars.insert(a.clone());
                alias_vars.insert(b.clone());
            }
            SmtAtom::VarNotAlias { a, b } => {
                uf.ensure(a);
                uf.ensure(b);
                alias_vars.insert(a.clone());
                alias_vars.insert(b.clone());
                raw_not_alias.push((a.clone(), b.clone()));
            }
            SmtAtom::IsNull { var, is_null } => {
                uf.ensure(var);
                alias_vars.insert(var.clone());
                raw_nulls.push((var.clone(), *is_null));
            }
            SmtAtom::StrVarEq(a, b) => {
                uf.union(a, b);
                str_vars.insert(a.clone());
                str_vars.insert(b.clone());
            }
            SmtAtom::StrVarNe(a, b) => {
                uf.ensure(a);
                uf.ensure(b);
                str_vars.insert(a.clone());
                str_vars.insert(b.clone());
                raw_str_var_ne.push((a.clone(), b.clone()));
            }
            SmtAtom::StrEq(v, _)
            | SmtAtom::StrNe(v, _)
            | SmtAtom::StrPrefix(v, _)
            | SmtAtom::StrSuffix(v, _)
            | SmtAtom::StrContains(v, _)
            | SmtAtom::StrLenCmp { var: v, .. }
            | SmtAtom::StrCharset { var: v, .. } => {
                uf.ensure(v);
                str_vars.insert(v.clone());
            }
            SmtAtom::LinearCmp { lhs, .. } => {
                for (v, &c) in &lhs.terms {
                    if c != 0 {
                        lin_vars.insert(v.clone());
                    }
                }
            }
        }
    }

    // Check VarNotAlias and StrVarNe against equivalence classes.
    for (a, b) in &raw_not_alias {
        if uf.find(a) == uf.find(b) {
            return SmtResult::Unsat(format!(
                "aliasing contradiction: `{}` and `{}` are both aliased and non-aliased",
                a.0, b.0
            ));
        }
    }
    for (a, b) in &raw_str_var_ne {
        if uf.find(a) == uf.find(b) {
            return SmtResult::Unsat(format!(
                "string equivalence contradiction: `{}` == `{}` and `{}` != `{}`",
                a.0, b.0, a.0, b.0
            ));
        }
    }

    // Merge IsNull over equivalence classes.
    let mut class_null: HashMap<usize, bool> = HashMap::new();
    for (var, is_null) in &raw_nulls {
        let rep = uf.find(var);
        if let Some(&prev) = class_null.get(&rep) {
            if prev != *is_null {
                return SmtResult::Unsat(format!(
                    "nullability contradiction on equivalence class of `{}`",
                    var.0
                ));
            }
        } else {
            class_null.insert(rep, *is_null);
        }
    }

    // Build internal EUF witness maps for final verification.
    let mut ptr_ids: HashMap<SmtVar, usize> = HashMap::new();
    let mut null_model: HashMap<SmtVar, bool> = HashMap::new();
    for v in &alias_vars {
        let rep = uf.find(v);
        ptr_ids.insert(v.clone(), rep);
        if let Some(&n) = class_null.get(&rep) {
            null_model.insert(v.clone(), n);
        }
    }

    // Propagate string-ness across VarAlias equivalence classes so aliased vars share strings.
    let mut str_class_reps: BTreeSet<usize> = BTreeSet::new();
    for v in &str_vars {
        str_class_reps.insert(uf.find(v));
    }
    for v in &alias_vars {
        let rep = uf.find(v);
        if str_class_reps.contains(&rep) {
            str_vars.insert(v.clone());
        }
    }

    // -------------------------------------------------------------------------
    // Phase 2: String Theory Closure per Equivalence Class
    // -------------------------------------------------------------------------
    let mut str_classes: BTreeMap<usize, StrClassInfo> = BTreeMap::new();
    for v in &str_vars {
        let rep = uf.find(v);
        let info = str_classes
            .entry(rep)
            .or_insert_with(|| StrClassInfo::new(v.clone()));
        info.members.push(v.clone());
    }

    for atom in atoms {
        match atom {
            SmtAtom::StrEq(v, s) => {
                let rep = uf.find(v);
                let info = str_classes.get_mut(&rep).expect("registered str class");
                if let Some(prev) = &info.eq_val {
                    if prev != s {
                        return SmtResult::Unsat(format!(
                            "string equality contradiction on `{}`: {:?} != {:?}",
                            v.0, prev, s
                        ));
                    }
                } else {
                    info.eq_val = Some(s.clone());
                }
            }
            SmtAtom::StrNe(v, s) => {
                let rep = uf.find(v);
                let info = str_classes.get_mut(&rep).expect("registered str class");
                info.ne_vals.insert(s.clone());
            }
            SmtAtom::StrPrefix(v, p) => {
                let rep = uf.find(v);
                let info = str_classes.get_mut(&rep).expect("registered str class");
                info.prefixes.push(p.clone());
            }
            SmtAtom::StrSuffix(v, sf) => {
                let rep = uf.find(v);
                let info = str_classes.get_mut(&rep).expect("registered str class");
                info.suffixes.push(sf.clone());
            }
            SmtAtom::StrContains(v, sub) => {
                let rep = uf.find(v);
                let info = str_classes.get_mut(&rep).expect("registered str class");
                info.contains.push(sub.clone());
            }
            SmtAtom::StrCharset { var, allowed } => {
                let rep = uf.find(var);
                let info = str_classes.get_mut(&rep).expect("registered str class");
                info.has_charset = true;
                for (dst, &src) in info.charset.iter_mut().zip(allowed.iter()) {
                    *dst &= src;
                }
            }
            _ => {}
        }
    }

    // Propagate StrVarNe with concrete StrEq values across distinct classes.
    let mut class_ne_pairs: Vec<(usize, usize)> = Vec::new();
    for (a, b) in &raw_str_var_ne {
        let ra = uf.find(a);
        let rb = uf.find(b);
        class_ne_pairs.push((ra, rb));
        let eq_a = str_classes.get(&ra).and_then(|c| c.eq_val.clone());
        let eq_b = str_classes.get(&rb).and_then(|c| c.eq_val.clone());
        if let (Some(sa), Some(sb)) = (&eq_a, &eq_b)
            && sa == sb
        {
            return SmtResult::Unsat(format!(
                "string disequality contradiction: `{}` == `{}` == {:?}",
                a.0, b.0, sa
            ));
        }
        if let Some(sa) = eq_a
            && let Some(cb) = str_classes.get_mut(&rb)
        {
            cb.ne_vals.insert(sa);
        }
        if let Some(sb) = eq_b
            && let Some(ca) = str_classes.get_mut(&ra)
        {
            ca.ne_vals.insert(sb);
        }
    }

    // Validate each string equivalence class and derive sound length constraints.
    for info in str_classes.values_mut() {
        if let Err(reason) = info.analyze_and_tighten() {
            return SmtResult::Unsat(reason);
        }
    }

    // -------------------------------------------------------------------------
    // Phase 3: Build Exact LIA System (LinearCmp + Linked String Lengths)
    // -------------------------------------------------------------------------
    let mut lia = LiaSystem::default();
    for v in &lin_vars {
        lia.register_var(v);
    }

    // Register string length variables, non-negativity, equivalence equalities, and string bounds.
    let mut len_var_to_class: HashMap<SmtVar, usize> = HashMap::new();
    for (&rep, info) in &str_classes {
        let rep_len_var = info.rep_var.len_var();
        lia.register_length_var(&rep_len_var);
        len_var_to_class.insert(rep_len_var.clone(), rep);

        // Equate every member's __len__<member> with __len__<rep_var>.
        for member in &info.members {
            let m_len = member.len_var();
            lia.register_length_var(&m_len);
            len_var_to_class.insert(m_len.clone(), rep);
            if m_len != rep_len_var {
                let mut eq_terms = BTreeMap::new();
                eq_terms.insert(m_len, 1);
                eq_terms.insert(rep_len_var.clone(), -1);
                lia.add_eq_raw(eq_terms, 0);
            }
        }

        if let Some(s) = &info.eq_val {
            let exact_len = s.len() as i128;
            let mut eq_terms = BTreeMap::new();
            eq_terms.insert(rep_len_var.clone(), 1);
            lia.add_eq_raw(eq_terms, exact_len);
        } else if info.has_charset && info.allowed_bytes.is_empty() {
            // Empty charset forces length == 0.
            let mut eq_terms = BTreeMap::new();
            eq_terms.insert(rep_len_var.clone(), 1);
            lia.add_eq_raw(eq_terms, 0);
        } else {
            // Sound lower bound from prefix/suffix overlap, contains, and `!= ""`.
            let min_len = info.min_len as i128;
            if min_len > 0 {
                // -len <= -min_len
                let mut terms = BTreeMap::new();
                terms.insert(rep_len_var.clone(), -1);
                lia.add_le_raw(terms, -min_len);
            }
        }
    }

    // Add all user LinearCmp and StrLenCmp atoms into LIA.
    for atom in atoms {
        match atom {
            SmtAtom::LinearCmp { lhs, op, rhs } => {
                if let Err(reason) = lia.add_linear_cmp(lhs, *op, *rhs) {
                    return SmtResult::Unsat(reason);
                }
            }
            SmtAtom::StrLenCmp { var, op, rhs } => {
                let lhs = LinearExpr::from_var(var.len_var());
                if let Err(reason) = lia.add_linear_cmp(&lhs, *op, *rhs) {
                    return SmtResult::Unsat(reason);
                }
            }
            _ => {}
        }
    }

    // -------------------------------------------------------------------------
    // Phase 4: Exact LIA Solving (Gaussian Elimination + Intervals + DBM)
    // -------------------------------------------------------------------------
    if let Err(reason) = lia.eliminate_equalities() {
        return SmtResult::Unsat(reason);
    }
    if let Err(reason) = lia.propagate_bounds_and_dbm() {
        return SmtResult::Unsat(reason);
    }

    // Post-LIA exact string checks for classes whose length is uniquely fixed.
    for info in str_classes.values() {
        if let Some(fixed_len) = lia.fixed_value(&info.rep_var.len_var())
            && let Err(reason) = info.check_fixed_length(fixed_len)
        {
            return SmtResult::Unsat(reason);
        }
    }

    // -------------------------------------------------------------------------
    // Phase 5: Coupled Model Synthesis + Mandatory Independent Verification
    // -------------------------------------------------------------------------
    let ctx = SynthesisCtx {
        atoms,
        bools: &bools,
        ptr_ids: &ptr_ids,
        null_model: &null_model,
        str_classes: &str_classes,
        class_ne_pairs: &class_ne_pairs,
        len_var_to_class: &len_var_to_class,
    };

    if let Some(model) = lia.synthesize_verified_model(&ctx) {
        SmtResult::Sat(model)
    } else {
        SmtResult::Unknown
    }
}

/// Convenience helper returning `true` iff [`solve_conjunction`] proves [`SmtResult::Unsat`].
#[inline]
pub fn is_unsat(atoms: &[SmtAtom]) -> bool {
    matches!(solve_conjunction(atoms), SmtResult::Unsat(_))
}

// =============================================================================
// EUF Union-Find (Iterative Path Compression — Zero Stack Risk)
// =============================================================================

#[derive(Default)]
struct UnionFind {
    var_to_id: HashMap<SmtVar, usize>,
    parent: Vec<usize>,
    rank: Vec<u8>,
}

impl UnionFind {
    fn ensure(&mut self, v: &SmtVar) -> usize {
        if let Some(&id) = self.var_to_id.get(v) {
            return id;
        }
        let id = self.parent.len();
        self.var_to_id.insert(v.clone(), id);
        self.parent.push(id);
        self.rank.push(0);
        id
    }

    fn find_id(&mut self, mut x: usize) -> usize {
        let mut root = x;
        while self.parent[root] != root {
            root = self.parent[root];
        }
        while self.parent[x] != root {
            let next = self.parent[x];
            self.parent[x] = root;
            x = next;
        }
        root
    }

    fn find(&mut self, v: &SmtVar) -> usize {
        let id = self.ensure(v);
        self.find_id(id)
    }

    fn union(&mut self, a: &SmtVar, b: &SmtVar) {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return;
        }
        if self.rank[ra] < self.rank[rb] {
            self.parent[ra] = rb;
        } else if self.rank[ra] > self.rank[rb] {
            self.parent[rb] = ra;
        } else {
            self.parent[rb] = ra;
            self.rank[ra] = self.rank[ra].saturating_add(1);
        }
    }
}
