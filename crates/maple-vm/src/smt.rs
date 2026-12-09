//! Zero-dependency, `#![forbid(unsafe_code)]` combined SMT micro-solver for
//! Maple-MVM path feasibility and witness synthesis.
//!
//! Combines three cooperating decidable/semi-decidable theories over conjunctions
//! of [`SmtAtom`] constraints:
//! 1. **EUF / Congruence & Nullability Closure** (Union-Find over `VarAlias` and
//!    `StrVarEq`, `BoolPred` consistency, `IsNull` propagation, `VarNotAlias` and
//!    `StrVarNe` contradiction detection).
//! 2. **Exact Linear Integer Arithmetic (LIA)** over `i128` using checked arithmetic:
//!    GCD parity detection (`2*x == 3` -> `Unsat`), bounded Gaussian elimination
//!    with Euclidean row reduction and unit-coefficient substitution, multi-variable
//!    interval propagation, disequality boundary tightening, and Bellman-Ford
//!    Difference-Bound Matrix (DBM) negative-cycle detection with explicit
//!    verified negative-cycle proof extraction.
//! 3. **String + Length Theory** linked to LIA via `__len__<var>`: prefix/suffix
//!    compatibility, charset intersection, exact overlap lower bounds, fixed-length
//!    forced-overlap checks, and constructive string synthesis.
//!
//! ### Soundness Guarantee
//! - Every `Unsat` result is backed by an exact mathematical contradiction over
//!   the non-overflowing subset of input constraints (weakening a conjunction is
//!   strictly sound for `Unsat`).
//! - Every `Sat(model)` result is independently verified against **every** input
//!   [`SmtAtom`] before being returned.
//! - Arithmetic overflow or solver budget exhaustion returns [`SmtResult::Unknown`],
//!   never panics and never emits a false `Unsat`.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// Maximum variable eliminations during Gaussian elimination.
const MAX_SUBSTITUTIONS: usize = 32;
/// Maximum Euclidean row-reduction steps for non-unit linear equalities.
const MAX_ROW_REDUCTIONS: usize = 32;
/// Maximum number of terms permitted in a derived linear constraint.
const MAX_CONSTRAINT_TERMS: usize = 32;
/// Maximum interval + DBM propagation rounds.
const MAX_PROP_ROUNDS: usize = 32;
/// Maximum variables admitted to Bellman-Ford DBM analysis.
const MAX_DBM_VARS: usize = 64;
/// Maximum edges admitted to Bellman-Ford DBM analysis.
const MAX_DBM_EDGES: usize = 512;
/// Maximum backtracking steps during LIA + String model search.
const MAX_SEARCH_STEPS: usize = 512;
/// Maximum backtracking branches explored during LIA + String model search.
const MAX_SEARCH_BACKTRACKS: usize = 64;
/// Maximum free variables explored with recursive backtracking (larger systems use greedy synthesis).
const MAX_RECURSIVE_VARS: usize = 64;
/// Maximum concrete string length allocated during witness synthesis (prevents OOM DoS).
const MAX_SYNTH_STR_LEN: usize = 4_096;
/// Maximum perturbation attempts when avoiding `StrNe` / `StrVarNe` collisions.
const MAX_STR_PERTURB_TRIES: usize = 32;

/// Symbolic variable identifier in the SMT micro-solver.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SmtVar(pub String);

impl SmtVar {
    /// Returns the canonical LIA length variable `__len__<var>` linked to a string variable.
    #[inline]
    fn len_var(&self) -> Self {
        Self(format!("__len__{}", self.0))
    }
}

/// Comparison operator for linear integer and string-length atoms.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl CmpOp {
    /// Logical negation of the comparison operator.
    #[inline]
    pub const fn negate(self) -> Self {
        match self {
            Self::Eq => Self::Ne,
            Self::Ne => Self::Eq,
            Self::Lt => Self::Ge,
            Self::Le => Self::Gt,
            Self::Gt => Self::Le,
            Self::Ge => Self::Lt,
        }
    }

    /// Evaluates `lhs <self> rhs`.
    #[inline]
    pub const fn eval(self, lhs: i128, rhs: i128) -> bool {
        match self {
            Self::Eq => lhs == rhs,
            Self::Ne => lhs != rhs,
            Self::Lt => lhs < rhs,
            Self::Le => lhs <= rhs,
            Self::Gt => lhs > rhs,
            Self::Ge => lhs >= rhs,
        }
    }
}

/// Canonical linear integer expression `sum(c_i * x_i) + constant`.
///
/// Zero-coefficient entries are dropped by all algebraic operations.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct LinearExpr {
    pub terms: BTreeMap<SmtVar, i128>,
    pub constant: i128,
}

impl LinearExpr {
    /// The constant zero expression `0`.
    #[inline]
    pub fn zero() -> Self {
        Self {
            terms: BTreeMap::new(),
            constant: 0,
        }
    }

    /// Constant expression `k`.
    #[inline]
    pub fn from_const(k: i128) -> Self {
        Self {
            terms: BTreeMap::new(),
            constant: k,
        }
    }

    /// Single-variable expression `1 * v`.
    #[inline]
    pub fn from_var(v: SmtVar) -> Self {
        let mut terms = BTreeMap::new();
        terms.insert(v, 1);
        Self { terms, constant: 0 }
    }

    /// Checked addition `self + other`. Returns `None` on `i128` overflow.
    pub fn add(&self, other: &Self) -> Option<Self> {
        let constant = self.constant.checked_add(other.constant)?;
        let mut terms = BTreeMap::new();
        for (v, &c) in &self.terms {
            if c != 0 {
                terms.insert(v.clone(), c);
            }
        }
        for (v, &c) in &other.terms {
            if c == 0 {
                continue;
            }
            let sum = match terms.get(v) {
                Some(&prev) => prev.checked_add(c)?,
                None => c,
            };
            if sum == 0 {
                terms.remove(v);
            } else {
                terms.insert(v.clone(), sum);
            }
        }
        Some(Self { terms, constant })
    }

    /// Checked subtraction `self - other`. Returns `None` on `i128` overflow.
    pub fn sub(&self, other: &Self) -> Option<Self> {
        let constant = self.constant.checked_sub(other.constant)?;
        let mut terms = BTreeMap::new();
        for (v, &c) in &self.terms {
            if c != 0 {
                terms.insert(v.clone(), c);
            }
        }
        for (v, &c) in &other.terms {
            if c == 0 {
                continue;
            }
            let diff = match terms.get(v) {
                Some(&prev) => prev.checked_sub(c)?,
                None => 0_i128.checked_sub(c)?,
            };
            if diff == 0 {
                terms.remove(v);
            } else {
                terms.insert(v.clone(), diff);
            }
        }
        Some(Self { terms, constant })
    }

    /// Checked scalar multiplication `k * self`. Returns `None` on `i128` overflow.
    pub fn scale(&self, k: i128) -> Option<Self> {
        if k == 0 {
            return Some(Self::zero());
        }
        let constant = self.constant.checked_mul(k)?;
        let mut terms = BTreeMap::new();
        for (v, &c) in &self.terms {
            if c == 0 {
                continue;
            }
            let scaled = c.checked_mul(k)?;
            if scaled != 0 {
                terms.insert(v.clone(), scaled);
            }
        }
        Some(Self { terms, constant })
    }

    /// Checked negation `-self`. Returns `None` on `i128` overflow (e.g. `i128::MIN`).
    #[inline]
    pub fn negate(&self) -> Option<Self> {
        let constant = self.constant.checked_neg()?;
        let mut terms = BTreeMap::new();
        for (v, &c) in &self.terms {
            if c == 0 {
                continue;
            }
            terms.insert(v.clone(), c.checked_neg()?);
        }
        Some(Self { terms, constant })
    }

    /// Evaluates the expression under a concrete integer assignment.
    ///
    /// Returns `None` if any non-zero-coefficient variable is missing or if
    /// intermediate arithmetic overflows `i128`.
    pub fn eval(&self, vals: &HashMap<SmtVar, i128>) -> Option<i128> {
        let mut acc = self.constant;
        for (v, &c) in &self.terms {
            if c == 0 {
                continue;
            }
            let &x = vals.get(v)?;
            let prod = c.checked_mul(x)?;
            acc = acc.checked_add(prod)?;
        }
        Some(acc)
    }
}

/// Atomic constraint in the combined EUF + LIA + String theory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SmtAtom {
    /// Linear integer comparison `lhs <op> rhs`.
    LinearCmp {
        lhs: LinearExpr,
        op: CmpOp,
        rhs: i128,
    },
    /// Concrete string equality `var == literal`.
    StrEq(SmtVar, String),
    /// Concrete string disequality `var != literal`.
    StrNe(SmtVar, String),
    /// Symbolic string variable equality `a == b`.
    StrVarEq(SmtVar, SmtVar),
    /// Symbolic string variable disequality `a != b`.
    StrVarNe(SmtVar, SmtVar),
    /// String prefix constraint `var.starts_with(prefix)`.
    StrPrefix(SmtVar, String),
    /// String suffix constraint `var.ends_with(suffix)`.
    StrSuffix(SmtVar, String),
    /// String substring constraint `var.contains(needle)`.
    StrContains(SmtVar, String),
    /// String byte-length comparison `len(var) <op> rhs`, linked to LIA via `__len__<var>`.
    StrLenCmp { var: SmtVar, op: CmpOp, rhs: i128 },
    /// ASCII character-set restriction: every byte `b` of `var` must satisfy `b < 128 && allowed[b]`.
    StrCharset { var: SmtVar, allowed: [bool; 128] },
    /// Opaque boolean predicate truth assignment (EUF consistency).
    BoolPred { key: String, val: bool },
    /// Pointer/reference nullability constraint.
    IsNull { var: SmtVar, is_null: bool },
    /// Pointer/reference equality (aliasing).
    VarAlias { a: SmtVar, b: SmtVar },
    /// Pointer/reference disequality (non-aliasing).
    VarNotAlias { a: SmtVar, b: SmtVar },
}

/// Concrete satisfying assignment verified against all input [`SmtAtom`] constraints.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SmtModel {
    pub ints: HashMap<SmtVar, i128>,
    pub strs: HashMap<SmtVar, String>,
    pub bools: HashMap<String, bool>,
}

/// Result of solving a conjunction of [`SmtAtom`] constraints.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SmtResult {
    /// Satisfiable with a fully verified concrete witness model.
    Sat(SmtModel),
    /// Mathematically unsatisfiable, with a concise reason describing the contradiction.
    Unsat(String),
    /// Neither a verified witness nor a sound unsatisfiability proof could be obtained
    /// within the decidable fragment / resource budget.
    Unknown,
}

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

// =============================================================================
// String + Length Equivalence Class
// =============================================================================

struct StrClassInfo {
    rep_var: SmtVar,
    members: Vec<SmtVar>,
    eq_val: Option<String>,
    ne_vals: BTreeSet<String>,
    prefixes: Vec<String>,
    suffixes: Vec<String>,
    contains: Vec<String>,
    has_charset: bool,
    charset: [bool; 128],
    allowed_bytes: Vec<u8>,
    max_prefix: String,
    max_suffix: String,
    min_len: usize,
    preferred_len: usize,
}

impl StrClassInfo {
    fn new(rep_var: SmtVar) -> Self {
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

    fn analyze_and_tighten(&mut self) -> Result<(), String> {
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
    fn check_fixed_length(&self, fixed_len: i128) -> Result<(), String> {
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
    fn synthesize(&self, target_len: usize, forbidden: &HashSet<&str>) -> Option<String> {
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

// =============================================================================
// Exact Linear Integer Arithmetic (LIA) Engine
// =============================================================================

#[derive(Clone, Debug)]
struct LinConstraint {
    terms: BTreeMap<SmtVar, i128>,
    rhs: i128,
}

#[derive(Copy, Clone, Debug, Default)]
struct VarBound {
    lo: Option<i128>,
    hi: Option<i128>,
}

impl VarBound {
    fn tighten_lo(&mut self, new_lo: i128) -> Result<bool, ()> {
        let changed = match self.lo {
            Some(prev) if new_lo <= prev => false,
            _ => {
                self.lo = Some(new_lo);
                true
            }
        };
        if let (Some(l), Some(h)) = (self.lo, self.hi)
            && l > h
        {
            return Err(());
        }
        Ok(changed)
    }

    fn tighten_hi(&mut self, new_hi: i128) -> Result<bool, ()> {
        let changed = match self.hi {
            Some(prev) if new_hi >= prev => false,
            _ => {
                self.hi = Some(new_hi);
                true
            }
        };
        if let (Some(l), Some(h)) = (self.lo, self.hi)
            && l > h
        {
            return Err(());
        }
        Ok(changed)
    }

    #[inline]
    fn fixed(self) -> Option<i128> {
        match (self.lo, self.hi) {
            (Some(l), Some(h)) if l == h => Some(l),
            _ => None,
        }
    }
}

#[derive(Default)]
struct LiaSystem {
    vars: BTreeSet<SmtVar>,
    length_vars: HashSet<SmtVar>,
    equalities: Vec<LinConstraint>,
    le_ineqs: Vec<LinConstraint>,
    disequalities: Vec<LinConstraint>,
    substitutions: Vec<(SmtVar, LinearExpr)>,
    bounds: BTreeMap<SmtVar, VarBound>,
}

impl LiaSystem {
    fn register_var(&mut self, v: &SmtVar) {
        self.vars.insert(v.clone());
        self.bounds.entry(v.clone()).or_default();
    }

    fn register_length_var(&mut self, v: &SmtVar) {
        self.register_var(v);
        if self.length_vars.insert(v.clone()) {
            // Implicit non-negativity: -v <= 0 (i.e. v >= 0), kept in le_ineqs so
            // Gaussian elimination preserves it if `v` is substituted.
            let mut terms = BTreeMap::new();
            terms.insert(v.clone(), -1);
            self.le_ineqs.push(LinConstraint { terms, rhs: 0 });
            let _ = self.bounds.entry(v.clone()).or_default().tighten_lo(0);
        }
    }

    fn add_eq_raw(&mut self, mut terms: BTreeMap<SmtVar, i128>, rhs: i128) {
        terms.retain(|_, c| *c != 0);
        for v in terms.keys() {
            self.register_var(v);
        }
        self.equalities.push(LinConstraint { terms, rhs });
    }

    fn add_le_raw(&mut self, mut terms: BTreeMap<SmtVar, i128>, rhs: i128) {
        terms.retain(|_, c| *c != 0);
        for v in terms.keys() {
            self.register_var(v);
        }
        self.le_ineqs.push(LinConstraint { terms, rhs });
    }

    /// Normalizes `lhs <op> rhs` into exact integer constraints.
    ///
    /// On `i128` overflow, skips adding the overflowing constraint (sound weakening
    /// for UNSAT; mandatory final verification prevents any false SAT).
    fn add_linear_cmp(&mut self, lhs: &LinearExpr, op: CmpOp, rhs: i128) -> Result<(), String> {
        let mut terms: BTreeMap<SmtVar, i128> = BTreeMap::new();
        for (v, &c) in &lhs.terms {
            if c != 0 {
                self.register_var(v);
                terms.insert(v.clone(), c);
            }
        }

        // Constant-only comparison: evaluate directly without subtraction overflow.
        if terms.is_empty() {
            if !op.eval(lhs.constant, rhs) {
                return Err(format!(
                    "constant linear contradiction: {} {:?} {}",
                    lhs.constant, op, rhs
                ));
            }
            return Ok(());
        }

        let Some(k) = rhs.checked_sub(lhs.constant) else {
            return Ok(());
        };

        match op {
            CmpOp::Eq => {
                self.equalities.push(LinConstraint { terms, rhs: k });
            }
            CmpOp::Ne => {
                self.disequalities.push(LinConstraint { terms, rhs: k });
            }
            CmpOp::Le => {
                self.le_ineqs.push(LinConstraint { terms, rhs: k });
            }
            CmpOp::Lt => {
                if let Some(k_minus_1) = k.checked_sub(1) {
                    self.le_ineqs.push(LinConstraint {
                        terms,
                        rhs: k_minus_1,
                    });
                }
            }
            CmpOp::Ge => {
                if let (Some(neg_terms), Some(neg_k)) = (negate_terms(&terms), k.checked_neg()) {
                    self.le_ineqs.push(LinConstraint {
                        terms: neg_terms,
                        rhs: neg_k,
                    });
                } else if terms.len() == 1
                    && let Some((v, &c)) = terms.iter().next()
                    && c == 1
                {
                    // `x >= i128::MIN` is a tautology over i128; record `lo` safely.
                    let _ = self.bounds.entry(v.clone()).or_default().tighten_lo(k);
                }
            }
            CmpOp::Gt => {
                if let Some(k_plus_1) = k.checked_add(1)
                    && let (Some(neg_terms), Some(neg_rhs)) =
                        (negate_terms(&terms), k_plus_1.checked_neg())
                {
                    self.le_ineqs.push(LinConstraint {
                        terms: neg_terms,
                        rhs: neg_rhs,
                    });
                }
            }
        }
        Ok(())
    }

    /// Exact Gaussian elimination with GCD parity detection, Euclidean row reduction,
    /// and bounded unit-coefficient substitution.
    fn eliminate_equalities(&mut self) -> Result<(), String> {
        let mut subs_done = 0usize;
        let mut row_reds_done = 0usize;

        loop {
            // 1. Simplify all equalities with GCD parity check.
            let mut i = 0;
            while i < self.equalities.len() {
                self.equalities[i].terms.retain(|_, c| *c != 0);
                if self.equalities[i].terms.is_empty() {
                    if self.equalities[i].rhs != 0 {
                        return Err(format!(
                            "linear equality contradiction: 0 == {}",
                            self.equalities[i].rhs
                        ));
                    }
                    self.equalities.swap_remove(i);
                    continue;
                }

                // Special exact check for single-variable equality `c * x == rhs`.
                if self.equalities[i].terms.len() == 1 {
                    let (v, c) = self.equalities[i]
                        .terms
                        .iter()
                        .next()
                        .map(|(v, &c)| (v.clone(), c))
                        .expect("len == 1");
                    let rhs = self.equalities[i].rhs;
                    if c == i128::MIN {
                        if rhs == 0 {
                            self.equalities[i].terms.insert(v, 1);
                            self.equalities[i].rhs = 0;
                        } else if rhs == i128::MIN {
                            self.equalities[i].terms.insert(v, 1);
                            self.equalities[i].rhs = 1;
                        } else {
                            return Err(format!(
                                "integer divisibility contradiction: {} * {} == {}",
                                c, v.0, rhs
                            ));
                        }
                        i += 1;
                        continue;
                    }
                }

                let g = gcd_of_terms(&self.equalities[i].terms);
                if g > 1 {
                    let rhs_abs = self.equalities[i].rhs.unsigned_abs();
                    if !rhs_abs.is_multiple_of(g) {
                        return Err(format!(
                            "integer parity/divisibility contradiction: gcd={g} does not divide {}",
                            self.equalities[i].rhs
                        ));
                    }
                    if let Ok(g_i128) = i128::try_from(g) {
                        let mut ok = true;
                        let mut divided = BTreeMap::new();
                        for (v, &c) in &self.equalities[i].terms {
                            if let Some(q) = c.checked_div(g_i128) {
                                divided.insert(v.clone(), q);
                            } else {
                                ok = false;
                                break;
                            }
                        }
                        if ok && let Some(new_rhs) = self.equalities[i].rhs.checked_div(g_i128) {
                            self.equalities[i].terms = divided;
                            self.equalities[i].rhs = new_rhs;
                        }
                    }
                }
                i += 1;
            }

            if subs_done >= MAX_SUBSTITUTIONS {
                break;
            }

            // 2. Find best pivot equality with a ±1 coefficient (preferring 1-var, then shortest).
            let mut best_pivot: Option<(usize, SmtVar, i128, usize)> = None;
            for (idx, eq) in self.equalities.iter().enumerate() {
                let len = eq.terms.len();
                for (v, &c) in &eq.terms {
                    if c == 1 || c == -1 {
                        let better = match &best_pivot {
                            None => true,
                            Some((_, _, _, best_len)) => len < *best_len,
                        };
                        if better {
                            best_pivot = Some((idx, v.clone(), c, len));
                            break;
                        }
                    }
                }
                if matches!(best_pivot, Some((_, _, _, 1))) {
                    break;
                }
            }

            if let Some((pivot_idx, pivot_var, pivot_coeff, _)) = best_pivot {
                let eq = &self.equalities[pivot_idx];
                if let Some(replacement) = solve_unit_var(eq, &pivot_var, pivot_coeff)
                    && self.try_commit_substitution(pivot_idx, pivot_var, replacement)
                {
                    subs_done += 1;
                    continue;
                }
                // Substitution overflowed or grew too large; stop trying this pivot path.
                break;
            }

            // 3. No unit-coefficient equality found: try one unimodular Euclidean row reduction.
            if row_reds_done < MAX_ROW_REDUCTIONS && self.try_euclidean_row_reduction() {
                row_reds_done += 1;
                continue;
            }

            break;
        }

        // Convert any remaining uneliminated equalities into both `<=` and `>=` inequalities
        // so interval propagation and Bellman-Ford can still extract bounds and contradictions.
        for eq in &self.equalities {
            self.le_ineqs.push(eq.clone());
            if let (Some(neg_terms), Some(neg_rhs)) =
                (negate_terms(&eq.terms), eq.rhs.checked_neg())
            {
                self.le_ineqs.push(LinConstraint {
                    terms: neg_terms,
                    rhs: neg_rhs,
                });
            }
        }

        Ok(())
    }

    /// Checks whether substituting `pivot_var -> replacement` succeeds without overflow or blowup
    /// across all constraints, and if so commits it atomically.
    fn try_commit_substitution(
        &mut self,
        pivot_idx: usize,
        pivot_var: SmtVar,
        replacement: LinearExpr,
    ) -> bool {
        let mut next_eqs = Vec::with_capacity(self.equalities.len().saturating_sub(1));
        for (idx, eq) in self.equalities.iter().enumerate() {
            if idx == pivot_idx {
                continue;
            }
            let Some(subbed) = substitute_constraint(eq, &pivot_var, &replacement) else {
                return false;
            };
            next_eqs.push(subbed);
        }

        let mut next_les = Vec::with_capacity(self.le_ineqs.len());
        for le in &self.le_ineqs {
            let Some(subbed) = substitute_constraint(le, &pivot_var, &replacement) else {
                return false;
            };
            next_les.push(subbed);
        }

        let mut next_nes = Vec::with_capacity(self.disequalities.len());
        for ne in &self.disequalities {
            let Some(subbed) = substitute_constraint(ne, &pivot_var, &replacement) else {
                return false;
            };
            next_nes.push(subbed);
        }

        self.equalities = next_eqs;
        self.le_ineqs = next_les;
        self.disequalities = next_nes;
        self.substitutions.push((pivot_var, replacement));
        true
    }

    /// Performs one unimodular integer row reduction `eq_j <- eq_j - q * eq_i` where `|c_i| <= |c_j|`.
    fn try_euclidean_row_reduction(&mut self) -> bool {
        let n = self.equalities.len().min(16);
        for i in 0..n {
            for j in (i + 1)..n {
                for (v, &ci) in &self.equalities[i].terms {
                    let Some(&cj) = self.equalities[j].terms.get(v) else {
                        continue;
                    };
                    if ci == 0 || cj == 0 {
                        continue;
                    }
                    let (src, dst, c_small, c_big) = if ci.unsigned_abs() <= cj.unsigned_abs() {
                        (i, j, ci, cj)
                    } else {
                        (j, i, cj, ci)
                    };
                    let Some(q) = c_big.checked_div(c_small) else {
                        continue;
                    };
                    if q == 0 {
                        continue;
                    }
                    if let Some(reduced) =
                        combine_constraints(&self.equalities[dst], &self.equalities[src], q)
                        && reduced.terms.len() <= MAX_CONSTRAINT_TERMS
                    {
                        self.equalities[dst] = reduced;
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Fixed-point Interval Propagation + Disequality Boundary Tightening + DBM Bellman-Ford.
    fn propagate_bounds_and_dbm(&mut self) -> Result<(), String> {
        // Pre-clean and GCD-tighten all inequalities.
        let mut idx = 0;
        while idx < self.le_ineqs.len() {
            self.le_ineqs[idx].terms.retain(|_, c| *c != 0);
            if self.le_ineqs[idx].terms.is_empty() {
                if self.le_ineqs[idx].rhs < 0 {
                    return Err(format!(
                        "linear inequality contradiction: 0 <= {}",
                        self.le_ineqs[idx].rhs
                    ));
                }
                self.le_ineqs.swap_remove(idx);
                continue;
            }
            let g = gcd_of_terms(&self.le_ineqs[idx].terms);
            if g > 1
                && let Ok(g_i128) = i128::try_from(g)
            {
                let mut ok = true;
                let mut divided = BTreeMap::new();
                for (v, &c) in &self.le_ineqs[idx].terms {
                    if let Some(q) = c.checked_div(g_i128) {
                        divided.insert(v.clone(), q);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok && let Some(new_rhs) = floor_div(self.le_ineqs[idx].rhs, g_i128) {
                    self.le_ineqs[idx].terms = divided;
                    self.le_ineqs[idx].rhs = new_rhs;
                }
            }
            idx += 1;
        }

        // Remove zero entries from disequalities and catch `0 != 0`.
        let mut d_idx = 0;
        while d_idx < self.disequalities.len() {
            self.disequalities[d_idx].terms.retain(|_, c| *c != 0);
            if self.disequalities[d_idx].terms.is_empty() {
                if self.disequalities[d_idx].rhs == 0 {
                    return Err("constant disequality contradiction: 0 != 0".to_string());
                }
                self.disequalities.swap_remove(d_idx);
                continue;
            }
            d_idx += 1;
        }

        for _round in 0..MAX_PROP_ROUNDS {
            let mut changed = false;

            // Pass A: 1-var and multi-var interval propagation.
            for le in &self.le_ineqs {
                if le.terms.len() == 1 {
                    let (v, &c) = le.terms.iter().next().expect("len == 1");
                    if tighten_single_var_bound(&mut self.bounds, v, c, le.rhs)? {
                        changed = true;
                    }
                    continue;
                }

                // Multi-variable bound propagation (`sum c_i * x_i <= rhs`).
                let mut term_mins: Vec<(&SmtVar, i128, Option<i128>)> =
                    Vec::with_capacity(le.terms.len());
                let mut missing_count = 0usize;
                let mut sum_known: i128 = 0;
                let mut overflowed = false;

                for (v, &c) in &le.terms {
                    let b = self.bounds.get(v).copied().unwrap_or_default();
                    let min_contrib = if c > 0 {
                        b.lo.and_then(|l| c.checked_mul(l))
                    } else {
                        b.hi.and_then(|h| c.checked_mul(h))
                    };
                    match min_contrib {
                        Some(m) => match sum_known.checked_add(m) {
                            Some(s) => sum_known = s,
                            None => {
                                overflowed = true;
                                break;
                            }
                        },
                        None => missing_count += 1,
                    }
                    term_mins.push((v, c, min_contrib));
                }

                if overflowed || missing_count > 1 {
                    continue;
                }

                if missing_count == 0 {
                    if sum_known > le.rhs {
                        return Err(format!(
                            "interval bound contradiction: min_sum {sum_known} > rhs {}",
                            le.rhs
                        ));
                    }
                    for (v, c, min_c) in term_mins {
                        let Some(m) = min_c else { continue };
                        let Some(rest_min) = sum_known.checked_sub(m) else {
                            continue;
                        };
                        let Some(rem) = le.rhs.checked_sub(rest_min) else {
                            continue;
                        };
                        if tighten_single_var_bound(&mut self.bounds, v, c, rem)? {
                            changed = true;
                        }
                    }
                } else {
                    // Exactly one term is missing its bounding endpoint: tighten that unique var.
                    for (v, c, min_c) in term_mins {
                        if min_c.is_none()
                            && let Some(rem) = le.rhs.checked_sub(sum_known)
                            && tighten_single_var_bound(&mut self.bounds, v, c, rem)?
                        {
                            changed = true;
                        }
                    }
                }
            }

            // Pass B: Disequality checking and boundary tightening.
            for ne in &self.disequalities {
                // Evaluate if all variables in `ne` are fixed (`lo == hi`).
                let mut all_fixed = true;
                let mut sum: i128 = 0;
                for (v, &c) in &ne.terms {
                    let Some(val) = self.bounds.get(v).and_then(|b| b.fixed()) else {
                        all_fixed = false;
                        break;
                    };
                    let Some(prod) = c.checked_mul(val) else {
                        all_fixed = false;
                        break;
                    };
                    let Some(next) = sum.checked_add(prod) else {
                        all_fixed = false;
                        break;
                    };
                    sum = next;
                }
                if all_fixed && sum == ne.rhs {
                    return Err(format!(
                        "disequality contradiction: expression fixed to {} != {}",
                        sum, ne.rhs
                    ));
                }

                // Single-variable disequality `c * x != rhs` can tighten endpoint `lo` or `hi`.
                if ne.terms.len() == 1 {
                    let (v, &c) = ne.terms.iter().next().expect("len == 1");
                    if c != 0
                        && ne.rhs.checked_rem(c) == Some(0)
                        && let Some(forbid) = ne.rhs.checked_div(c)
                    {
                        let entry = self.bounds.entry(v.clone()).or_default();
                        if entry.lo == Some(forbid)
                            && let Some(next_lo) = forbid.checked_add(1)
                        {
                            if entry.tighten_lo(next_lo).is_err() {
                                return Err(format!(
                                    "disequality emptied domain of `{}` at {forbid}",
                                    v.0
                                ));
                            }
                            changed = true;
                        }
                        if entry.hi == Some(forbid)
                            && let Some(next_hi) = forbid.checked_sub(1)
                        {
                            if entry.tighten_hi(next_hi).is_err() {
                                return Err(format!(
                                    "disequality emptied domain of `{}` at {forbid}",
                                    v.0
                                ));
                            }
                            changed = true;
                        }
                    }
                }
            }

            // Pass C: Difference-Bound Matrix / Bellman-Ford negative-cycle & bound tightening.
            if self.run_dbm_bellman_ford()? {
                changed = true;
            }

            if !changed {
                break;
            }
        }

        Ok(())
    }

    /// Runs Bellman-Ford on all difference constraints `u - v <= w` and unary bounds.
    ///
    /// Negative cycles are **explicitly extracted and checked** via checked arithmetic
    /// before declaring `Err(Unsat)` so overflow can never cause a false UNSAT.
    fn run_dbm_bellman_ford(&mut self) -> Result<bool, String> {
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

    /// Returns the exact fixed value of `v` if `v` is uniquely determined after elimination & tightening.
    fn fixed_value(&self, v: &SmtVar) -> Option<i128> {
        let mut fixed_map: HashMap<SmtVar, i128> = HashMap::new();
        for (var, b) in &self.bounds {
            if let Some(val) = b.fixed() {
                fixed_map.insert(var.clone(), val);
            }
        }
        for (sub_var, expr) in self.substitutions.iter().rev() {
            if let Some(val) = expr.eval(&fixed_map) {
                fixed_map.insert(sub_var.clone(), val);
            }
        }
        fixed_map.get(v).copied()
    }

    /// Synthesizes a concrete model and verifies it against all original atoms.
    fn synthesize_verified_model(&self, ctx: &SynthesisCtx<'_>) -> Option<SmtModel> {
        let eliminated: HashSet<&SmtVar> = self.substitutions.iter().map(|(v, _)| v).collect();
        let mut free_vars: Vec<SmtVar> = self
            .vars
            .iter()
            .filter(|v| !eliminated.contains(*v))
            .cloned()
            .collect();

        // Order free variables: fixed first, then tightest interval width, then non-length/length.
        free_vars.sort_by(|a, b| {
            let ba = self.bounds.get(a).copied().unwrap_or_default();
            let bb = self.bounds.get(b).copied().unwrap_or_default();
            let rank = |bd: VarBound| -> (u8, u128) {
                match (bd.lo, bd.hi) {
                    (Some(l), Some(h)) if l == h => (0, 0),
                    (Some(l), Some(h)) => (1, h.abs_diff(l)),
                    (Some(_), None) | (None, Some(_)) => (2, u128::MAX),
                    (None, None) => (3, u128::MAX),
                }
            };
            rank(ba).cmp(&rank(bb)).then_with(|| a.cmp(b))
        });

        let mut assign: HashMap<SmtVar, i128> = HashMap::with_capacity(self.vars.len());

        // Large free-variable sets use iterative greedy synthesis (zero stack risk).
        if free_vars.len() > MAX_RECURSIVE_VARS {
            for v in &free_vars {
                let (lo, hi) = self.dynamic_bounds(v, &assign)?;
                let cands = self.candidates_for_var(v, lo, hi, ctx);
                let chosen = cands.into_iter().next()?;
                assign.insert(v.clone(), chosen);
            }
            return self.complete_and_verify(&assign, ctx);
        }

        let mut steps_left = MAX_SEARCH_STEPS;
        let mut backtracks_left = MAX_SEARCH_BACKTRACKS;
        self.search_recursive(
            &free_vars,
            0,
            &mut assign,
            ctx,
            &mut steps_left,
            &mut backtracks_left,
        )
    }

    fn search_recursive(
        &self,
        free_vars: &[SmtVar],
        depth: usize,
        assign: &mut HashMap<SmtVar, i128>,
        ctx: &SynthesisCtx<'_>,
        steps_left: &mut usize,
        backtracks_left: &mut usize,
    ) -> Option<SmtModel> {
        if *steps_left == 0 {
            return None;
        }
        *steps_left -= 1;

        if depth == free_vars.len() {
            return self.complete_and_verify(assign, ctx);
        }

        let var = &free_vars[depth];
        let (lo, hi) = self.dynamic_bounds(var, assign)?;
        let cands = self.candidates_for_var(var, lo, hi, ctx);

        for (ci, val) in cands.into_iter().enumerate() {
            if ci > 0 {
                if *backtracks_left == 0 {
                    break;
                }
                *backtracks_left -= 1;
            }
            assign.insert(var.clone(), val);
            if self.partial_consistent(assign)
                && let Some(model) = self.search_recursive(
                    free_vars,
                    depth + 1,
                    assign,
                    ctx,
                    steps_left,
                    backtracks_left,
                )
            {
                return Some(model);
            }
            assign.remove(var);
        }
        None
    }

    /// Dynamically tightens `[lo, hi]` for `var` using all inequalities where `var` is the
    /// sole remaining unassigned variable.
    fn dynamic_bounds(
        &self,
        var: &SmtVar,
        assign: &HashMap<SmtVar, i128>,
    ) -> Option<(Option<i128>, Option<i128>)> {
        let mut b = self.bounds.get(var).copied().unwrap_or_default();

        for le in &self.le_ineqs {
            let Some(&c_var) = le.terms.get(var) else {
                continue;
            };
            let mut rest_sum: i128 = 0;
            let mut all_others_assigned = true;
            for (other, &c_other) in &le.terms {
                if other == var {
                    continue;
                }
                let Some(&val) = assign.get(other) else {
                    all_others_assigned = false;
                    break;
                };
                let Some(prod) = c_other.checked_mul(val) else {
                    all_others_assigned = false;
                    break;
                };
                let Some(next) = rest_sum.checked_add(prod) else {
                    all_others_assigned = false;
                    break;
                };
                rest_sum = next;
            }
            if !all_others_assigned {
                continue;
            }
            let Some(rem) = le.rhs.checked_sub(rest_sum) else {
                continue;
            };
            if c_var > 0 {
                if let Some(hi) = floor_div(rem, c_var) {
                    b.tighten_hi(hi).ok()?;
                }
            } else if c_var < 0
                && let (Some(d), Some(neg_rem)) = (c_var.checked_neg(), rem.checked_neg())
                && let Some(lo) = ceil_div(neg_rem, d)
            {
                b.tighten_lo(lo).ok()?;
            }
        }

        Some((b.lo, b.hi))
    }

    /// Checks whether all fully-assigned inequalities and disequalities hold under `assign`.
    fn partial_consistent(&self, assign: &HashMap<SmtVar, i128>) -> bool {
        for le in &self.le_ineqs {
            if let Some(sum) = eval_terms(&le.terms, assign)
                && sum > le.rhs
            {
                return false;
            }
        }
        for ne in &self.disequalities {
            if let Some(sum) = eval_terms(&ne.terms, assign)
                && sum == ne.rhs
            {
                return false;
            }
        }
        true
    }

    /// Generates a bounded, deduplicated list of candidate `i128` values inside `[lo, hi]`.
    fn candidates_for_var(
        &self,
        var: &SmtVar,
        lo: Option<i128>,
        hi: Option<i128>,
        ctx: &SynthesisCtx<'_>,
    ) -> Vec<i128> {
        let mut out: Vec<i128> = Vec::with_capacity(12);
        let in_range = |v: i128| -> bool { lo.is_none_or(|l| v >= l) && hi.is_none_or(|h| v <= h) };
        let mut push = |v: i128| {
            if in_range(v) && !out.contains(&v) {
                out.push(v);
            }
        };

        if let (Some(l), Some(h)) = (lo, hi)
            && l == h
        {
            push(l);
            return out;
        }

        // For string length variables, prefer `preferred_len` and small valid non-negative lengths.
        if self.length_vars.contains(var) {
            if let Some(&rep) = ctx.len_var_to_class.get(var)
                && let Some(info) = ctx.str_classes.get(&rep)
            {
                push(info.preferred_len as i128);
                if let Some(p1) = (info.preferred_len as i128).checked_add(1) {
                    push(p1);
                }
            }
            if let Some(l) = lo {
                push(l);
                for delta in 1..=5 {
                    if let Some(v) = l.checked_add(delta) {
                        push(v);
                    }
                }
            } else {
                for v in 0..=5 {
                    push(v);
                }
            }
            if let Some(h) = hi {
                if h <= MAX_SYNTH_STR_LEN as i128 {
                    push(h);
                }
                if let Some(l) = lo {
                    push(checked_midpoint(l, h.min(MAX_SYNTH_STR_LEN as i128)));
                }
            }
            return out;
        }

        // General integer variables: boundaries, small integers, midpoint, and small offsets.
        if let Some(l) = lo {
            push(l);
        }
        if let Some(h) = hi {
            push(h);
        }
        push(0);
        push(1);
        push(-1);
        if let (Some(l), Some(h)) = (lo, hi) {
            push(checked_midpoint(l, h));
        }
        if let Some(l) = lo {
            for delta in 1..=4 {
                if let Some(v) = l.checked_add(delta) {
                    push(v);
                }
            }
        }
        if let Some(h) = hi {
            for delta in 1..=4 {
                if let Some(v) = h.checked_sub(delta) {
                    push(v);
                }
            }
        }
        if lo.is_none() && hi.is_none() {
            push(2);
            push(-2);
            push(3);
        }
        out
    }

    /// Back-substitutes eliminated variables, synthesizes concrete strings, and runs
    /// mandatory verification against all original atoms.
    fn complete_and_verify(
        &self,
        free_assign: &HashMap<SmtVar, i128>,
        ctx: &SynthesisCtx<'_>,
    ) -> Option<SmtModel> {
        let mut ints = free_assign.clone();
        for (sub_var, expr) in self.substitutions.iter().rev() {
            let val = expr.eval(&ints)?;
            ints.insert(sub_var.clone(), val);
        }

        // Synthesize concrete strings for each equivalence class at its solved length.
        let mut class_strings: HashMap<usize, String> =
            HashMap::with_capacity(ctx.str_classes.len());
        // Synthesize constrained classes (`eq_val` or smaller lengths) first.
        let mut order: Vec<usize> = ctx.str_classes.keys().copied().collect();
        order.sort_by_key(|rep| {
            let info = &ctx.str_classes[rep];
            (if info.eq_val.is_some() { 0u8 } else { 1u8 }, *rep)
        });

        for rep in order {
            let info = &ctx.str_classes[&rep];
            let len_i128 = ints.get(&info.rep_var.len_var()).copied()?;
            let target_len = usize::try_from(len_i128).ok()?;

            // Collect strings already chosen for classes that must be unequal to `rep`.
            let mut forbidden: HashSet<&str> = HashSet::new();
            for &(ra, rb) in ctx.class_ne_pairs {
                if ra == rep
                    && let Some(s) = class_strings.get(&rb)
                {
                    forbidden.insert(s.as_str());
                } else if rb == rep
                    && let Some(s) = class_strings.get(&ra)
                {
                    forbidden.insert(s.as_str());
                }
            }

            let synthesized = info.synthesize(target_len, &forbidden)?;
            class_strings.insert(rep, synthesized);
        }

        let mut strs: HashMap<SmtVar, String> = HashMap::new();
        for (&rep, info) in ctx.str_classes {
            let s = class_strings.get(&rep)?;
            for member in &info.members {
                strs.insert(member.clone(), s.clone());
                ints.insert(member.len_var(), s.len() as i128);
            }
        }

        let model = SmtModel {
            ints,
            strs,
            bools: ctx.bools.clone(),
        };

        if verify_model(ctx.atoms, &model, ctx.ptr_ids, ctx.null_model) {
            Some(model)
        } else {
            None
        }
    }
}

struct SynthesisCtx<'a> {
    atoms: &'a [SmtAtom],
    bools: &'a HashMap<String, bool>,
    ptr_ids: &'a HashMap<SmtVar, usize>,
    null_model: &'a HashMap<SmtVar, bool>,
    str_classes: &'a BTreeMap<usize, StrClassInfo>,
    class_ne_pairs: &'a [(usize, usize)],
    len_var_to_class: &'a HashMap<SmtVar, usize>,
}

// =============================================================================
// Independent Mandatory Model Verifier
// =============================================================================

/// Independently verifies that `model` (plus internal pointer/null witness) satisfies
/// EVERY single input [`SmtAtom`].
fn verify_model(
    atoms: &[SmtAtom],
    model: &SmtModel,
    ptr_ids: &HashMap<SmtVar, usize>,
    null_model: &HashMap<SmtVar, bool>,
) -> bool {
    for atom in atoms {
        match atom {
            SmtAtom::LinearCmp { lhs, op, rhs } => {
                let Some(val) = lhs.eval(&model.ints) else {
                    return false;
                };
                if !op.eval(val, *rhs) {
                    return false;
                }
            }
            SmtAtom::StrEq(v, expected) => {
                if model.strs.get(v).map(String::as_str) != Some(expected.as_str()) {
                    return false;
                }
            }
            SmtAtom::StrNe(v, forbidden) => {
                let Some(actual) = model.strs.get(v) else {
                    return false;
                };
                if actual == forbidden {
                    return false;
                }
            }
            SmtAtom::StrVarEq(a, b) => {
                let (Some(sa), Some(sb)) = (model.strs.get(a), model.strs.get(b)) else {
                    return false;
                };
                if sa != sb {
                    return false;
                }
            }
            SmtAtom::StrVarNe(a, b) => {
                let (Some(sa), Some(sb)) = (model.strs.get(a), model.strs.get(b)) else {
                    return false;
                };
                if sa == sb {
                    return false;
                }
            }
            SmtAtom::StrPrefix(v, prefix) => {
                let Some(actual) = model.strs.get(v) else {
                    return false;
                };
                if !actual.starts_with(prefix.as_str()) {
                    return false;
                }
            }
            SmtAtom::StrSuffix(v, suffix) => {
                let Some(actual) = model.strs.get(v) else {
                    return false;
                };
                if !actual.ends_with(suffix.as_str()) {
                    return false;
                }
            }
            SmtAtom::StrContains(v, sub) => {
                let Some(actual) = model.strs.get(v) else {
                    return false;
                };
                if !actual.contains(sub.as_str()) {
                    return false;
                }
            }
            SmtAtom::StrLenCmp { var, op, rhs } => {
                let Some(actual) = model.strs.get(var) else {
                    return false;
                };
                if !op.eval(actual.len() as i128, *rhs) {
                    return false;
                }
            }
            SmtAtom::StrCharset { var, allowed } => {
                let Some(actual) = model.strs.get(var) else {
                    return false;
                };
                if !actual
                    .bytes()
                    .all(|b| (b as usize) < 128 && allowed[b as usize])
                {
                    return false;
                }
            }
            SmtAtom::BoolPred { key, val } => {
                if model.bools.get(key) != Some(val) {
                    return false;
                }
            }
            SmtAtom::IsNull { var, is_null } => {
                if null_model.get(var) != Some(is_null) {
                    return false;
                }
            }
            SmtAtom::VarAlias { a, b } => {
                let (Some(pa), Some(pb)) = (ptr_ids.get(a), ptr_ids.get(b)) else {
                    return false;
                };
                if pa != pb {
                    return false;
                }
                if (model.strs.contains_key(a) || model.strs.contains_key(b))
                    && model.strs.get(a) != model.strs.get(b)
                {
                    return false;
                }
                if null_model.get(a) != null_model.get(b) {
                    return false;
                }
            }
            SmtAtom::VarNotAlias { a, b } => {
                let (Some(pa), Some(pb)) = (ptr_ids.get(a), ptr_ids.get(b)) else {
                    return false;
                };
                if pa == pb {
                    return false;
                }
            }
        }
    }
    true
}

// =============================================================================
// Checked Exact Integer Math Helpers
// =============================================================================

#[inline]
fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn gcd_of_terms(terms: &BTreeMap<SmtVar, i128>) -> u128 {
    let mut g = 0u128;
    for &c in terms.values() {
        g = gcd_u128(g, c.unsigned_abs());
        if g == 1 {
            return 1;
        }
    }
    g
}

/// Exact mathematical `floor(n / d)` for `d > 0`.
#[inline]
fn floor_div(n: i128, d: i128) -> Option<i128> {
    if d <= 0 {
        return None;
    }
    n.checked_div_euclid(d)
}

/// Exact mathematical `ceil(n / d)` for `d > 0`.
#[inline]
fn ceil_div(n: i128, d: i128) -> Option<i128> {
    if d <= 0 {
        return None;
    }
    let q = n.checked_div_euclid(d)?;
    let r = n.checked_rem_euclid(d)?;
    if r == 0 { Some(q) } else { q.checked_add(1) }
}

/// Overflow-free midpoint `floor((a + b) / 2)` for `a <= b`.
#[inline]
fn checked_midpoint(a: i128, b: i128) -> i128 {
    if a >= b {
        return a;
    }
    // `a + (b - a) / 2` computed via `u128` difference so it never overflows `i128`.
    let half_diff = b.abs_diff(a) / 2;
    let delta = i128::try_from(half_diff).unwrap_or(0);
    a.saturating_add(delta)
}

fn negate_terms(terms: &BTreeMap<SmtVar, i128>) -> Option<BTreeMap<SmtVar, i128>> {
    let mut out = BTreeMap::new();
    for (v, &c) in terms {
        out.insert(v.clone(), c.checked_neg()?);
    }
    Some(out)
}

/// Given `pivot_coeff * pivot_var + rest == eq.rhs` with `pivot_coeff in {1, -1}`,
/// solves for `pivot_var = expr`.
fn solve_unit_var(eq: &LinConstraint, pivot_var: &SmtVar, pivot_coeff: i128) -> Option<LinearExpr> {
    let mut terms = BTreeMap::new();
    let constant = if pivot_coeff == 1 {
        for (v, &c) in &eq.terms {
            if v != pivot_var && c != 0 {
                terms.insert(v.clone(), c.checked_neg()?);
            }
        }
        eq.rhs
    } else if pivot_coeff == -1 {
        for (v, &c) in &eq.terms {
            if v != pivot_var && c != 0 {
                terms.insert(v.clone(), c);
            }
        }
        eq.rhs.checked_neg()?
    } else {
        return None;
    };
    Some(LinearExpr { terms, constant })
}

/// Substitutes `var -> expr` into `c` (`sum(c_i * x_i) <op> c.rhs`).
fn substitute_constraint(
    c: &LinConstraint,
    var: &SmtVar,
    expr: &LinearExpr,
) -> Option<LinConstraint> {
    let Some(&coeff) = c.terms.get(var) else {
        return Some(c.clone());
    };
    let mut terms = c.terms.clone();
    terms.remove(var);

    let const_shift = coeff.checked_mul(expr.constant)?;
    let rhs = c.rhs.checked_sub(const_shift)?;

    for (v, &ec) in &expr.terms {
        let delta = coeff.checked_mul(ec)?;
        let next = match terms.get(v) {
            Some(&prev) => prev.checked_add(delta)?,
            None => delta,
        };
        if next == 0 {
            terms.remove(v);
        } else {
            terms.insert(v.clone(), next);
        }
    }

    if terms.len() > MAX_CONSTRAINT_TERMS {
        return None;
    }
    Some(LinConstraint { terms, rhs })
}

/// Computes `dst - q * src` with checked arithmetic.
fn combine_constraints(dst: &LinConstraint, src: &LinConstraint, q: i128) -> Option<LinConstraint> {
    let rhs_sub = q.checked_mul(src.rhs)?;
    let rhs = dst.rhs.checked_sub(rhs_sub)?;
    let mut terms = dst.terms.clone();
    for (v, &sc) in &src.terms {
        let delta = q.checked_mul(sc)?;
        let next = match terms.get(v) {
            Some(&prev) => prev.checked_sub(delta)?,
            None => 0_i128.checked_sub(delta)?,
        };
        if next == 0 {
            terms.remove(v);
        } else {
            terms.insert(v.clone(), next);
        }
    }
    Some(LinConstraint { terms, rhs })
}

/// Tightens `v` in `bounds` from exact integer inequality `c * v <= rhs` (`c != 0`).
fn tighten_single_var_bound(
    bounds: &mut BTreeMap<SmtVar, VarBound>,
    v: &SmtVar,
    c: i128,
    rhs: i128,
) -> Result<bool, String> {
    let entry = bounds.entry(v.clone()).or_default();
    if c > 0 {
        if let Some(hi) = floor_div(rhs, c) {
            return entry.tighten_hi(hi).map_err(|()| {
                format!("empty interval for `{}`: lo={:?} > hi={hi}", v.0, entry.lo)
            });
        }
    } else if c < 0
        && let (Some(d), Some(neg_rhs)) = (c.checked_neg(), rhs.checked_neg())
        && let Some(lo) = ceil_div(neg_rhs, d)
    {
        return entry
            .tighten_lo(lo)
            .map_err(|()| format!("empty interval for `{}`: lo={lo} > hi={:?}", v.0, entry.hi));
    }
    Ok(false)
}

/// Evaluates `sum(c_i * x_i)` if every variable in `terms` is present in `assign`.
fn eval_terms(terms: &BTreeMap<SmtVar, i128>, assign: &HashMap<SmtVar, i128>) -> Option<i128> {
    let mut acc: i128 = 0;
    for (v, &c) in terms {
        let &x = assign.get(v)?;
        let prod = c.checked_mul(x)?;
        acc = acc.checked_add(prod)?;
    }
    Some(acc)
}

// =============================================================================
// Unit Tests
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn var(name: &str) -> SmtVar {
        SmtVar(name.to_string())
    }

    fn lin_var(name: &str) -> LinearExpr {
        LinearExpr::from_var(var(name))
    }

    fn ascii_charset(chars: &[u8]) -> [bool; 128] {
        let mut allowed = [false; 128];
        for &b in chars {
            if (b as usize) < 128 {
                allowed[b as usize] = true;
            }
        }
        allowed
    }

    #[test]
    fn test_cmp_op_negate_involution() {
        let all = [
            CmpOp::Eq,
            CmpOp::Ne,
            CmpOp::Lt,
            CmpOp::Le,
            CmpOp::Gt,
            CmpOp::Ge,
        ];
        for op in all {
            assert_eq!(op.negate().negate(), op);
            for a in -2..=2 {
                for b in -2..=2 {
                    assert_eq!(op.eval(a, b), !op.negate().eval(a, b));
                }
            }
        }
    }

    #[test]
    fn test_linear_expr_checked_ops_and_canonicalization() {
        let a = lin_var("a");
        let b = lin_var("b");
        let a_plus_b = a.add(&b).unwrap();
        let back_to_a = a_plus_b.sub(&b).unwrap();
        assert_eq!(back_to_a, a);
        assert!(!back_to_a.terms.contains_key(&var("b")));

        assert_eq!(
            LinearExpr::from_const(i128::MIN).scale(0),
            Some(LinearExpr::zero())
        );
        assert_eq!(LinearExpr::from_const(i128::MIN).negate(), None);
        assert_eq!(
            LinearExpr::from_const(i128::MAX).add(&LinearExpr::from_const(1)),
            None
        );
        assert_eq!(
            LinearExpr::from_const(i128::MIN).sub(&LinearExpr::from_const(1)),
            None
        );
    }

    #[test]
    fn test_coupled_linear_equalities_sat() {
        // a > 10 && a < 20 && b == a + 5 && a + b == 31  =>  a == 13, b == 18
        let a = lin_var("a");
        let b = lin_var("b");
        let b_minus_a = b.sub(&a).unwrap();
        let a_plus_b = a.add(&b).unwrap();

        let atoms = vec![
            SmtAtom::LinearCmp {
                lhs: a.clone(),
                op: CmpOp::Gt,
                rhs: 10,
            },
            SmtAtom::LinearCmp {
                lhs: a,
                op: CmpOp::Lt,
                rhs: 20,
            },
            SmtAtom::LinearCmp {
                lhs: b_minus_a,
                op: CmpOp::Eq,
                rhs: 5,
            },
            SmtAtom::LinearCmp {
                lhs: a_plus_b,
                op: CmpOp::Eq,
                rhs: 31,
            },
        ];

        match solve_conjunction(&atoms) {
            SmtResult::Sat(model) => {
                assert_eq!(model.ints.get(&var("a")), Some(&13));
                assert_eq!(model.ints.get(&var("b")), Some(&18));
            }
            other => panic!("expected Sat(a=13, b=18), got {other:?}"),
        }
    }

    #[test]
    fn test_non_unit_coupled_equalities_via_row_reduction() {
        // 2*x + 3*y == 7 && 4*x + 5*y == 13  =>  x == 2, y == 1
        let x = lin_var("x");
        let y = lin_var("y");
        let eq1 = x.scale(2).unwrap().add(&y.scale(3).unwrap()).unwrap();
        let eq2 = x.scale(4).unwrap().add(&y.scale(5).unwrap()).unwrap();
        let atoms = vec![
            SmtAtom::LinearCmp {
                lhs: eq1,
                op: CmpOp::Eq,
                rhs: 7,
            },
            SmtAtom::LinearCmp {
                lhs: eq2,
                op: CmpOp::Eq,
                rhs: 13,
            },
        ];
        match solve_conjunction(&atoms) {
            SmtResult::Sat(model) => {
                assert_eq!(model.ints.get(&var("x")), Some(&2));
                assert_eq!(model.ints.get(&var("y")), Some(&1));
            }
            other => panic!("expected Sat(x=2, y=1), got {other:?}"),
        }
    }

    #[test]
    fn test_integer_parity_unsat() {
        // 2*x == 3 is UNSAT over Z
        let two_x = lin_var("x").scale(2).unwrap();
        let atoms = vec![SmtAtom::LinearCmp {
            lhs: two_x,
            op: CmpOp::Eq,
            rhs: 3,
        }];
        assert!(is_unsat(&atoms), "2*x == 3 must be exact integer UNSAT");

        // 2*x + 4*y == 5 is also UNSAT over Z
        let lhs = lin_var("x")
            .scale(2)
            .unwrap()
            .add(&lin_var("y").scale(4).unwrap())
            .unwrap();
        assert!(is_unsat(&[SmtAtom::LinearCmp {
            lhs,
            op: CmpOp::Eq,
            rhs: 5,
        }]));
    }

    #[test]
    fn test_transitive_dbm_negative_cycle_unsat() {
        // x < y && y < z && z < x  =>  UNSAT
        let x = lin_var("x");
        let y = lin_var("y");
        let z = lin_var("z");
        let atoms = vec![
            SmtAtom::LinearCmp {
                lhs: x.sub(&y).unwrap(),
                op: CmpOp::Lt,
                rhs: 0,
            },
            SmtAtom::LinearCmp {
                lhs: y.sub(&z).unwrap(),
                op: CmpOp::Lt,
                rhs: 0,
            },
            SmtAtom::LinearCmp {
                lhs: z.sub(&x).unwrap(),
                op: CmpOp::Lt,
                rhs: 0,
            },
        ];
        assert!(is_unsat(&atoms), "x < y && y < z && z < x must be UNSAT");

        // Satisfiable strict chain x < y && y < z => Sat
        let sat_atoms = &atoms[..2];
        match solve_conjunction(sat_atoms) {
            SmtResult::Sat(model) => {
                let xv = model.ints[&var("x")];
                let yv = model.ints[&var("y")];
                let zv = model.ints[&var("z")];
                assert!(xv < yv && yv < zv);
            }
            other => panic!("expected Sat for x < y < z, got {other:?}"),
        }
    }

    #[test]
    fn test_correlated_interval_unsat() {
        // x > 10 && x < 5 => UNSAT
        let x = lin_var("x");
        assert!(is_unsat(&[
            SmtAtom::LinearCmp {
                lhs: x.clone(),
                op: CmpOp::Gt,
                rhs: 10,
            },
            SmtAtom::LinearCmp {
                lhs: x.clone(),
                op: CmpOp::Lt,
                rhs: 5,
            },
        ]));

        // x >= 1 && x <= 9 && x < 0 => UNSAT
        assert!(is_unsat(&[
            SmtAtom::LinearCmp {
                lhs: x.clone(),
                op: CmpOp::Ge,
                rhs: 1,
            },
            SmtAtom::LinearCmp {
                lhs: x.clone(),
                op: CmpOp::Le,
                rhs: 9,
            },
            SmtAtom::LinearCmp {
                lhs: x,
                op: CmpOp::Lt,
                rhs: 0,
            },
        ]));
    }

    #[test]
    fn test_disequality_unsat() {
        let x = lin_var("x");
        // x == 5 && x != 5 => UNSAT
        assert!(is_unsat(&[
            SmtAtom::LinearCmp {
                lhs: x.clone(),
                op: CmpOp::Eq,
                rhs: 5,
            },
            SmtAtom::LinearCmp {
                lhs: x.clone(),
                op: CmpOp::Ne,
                rhs: 5,
            },
        ]));

        // x >= 5 && x <= 5 && x != 5 => UNSAT
        assert!(is_unsat(&[
            SmtAtom::LinearCmp {
                lhs: x.clone(),
                op: CmpOp::Ge,
                rhs: 5,
            },
            SmtAtom::LinearCmp {
                lhs: x.clone(),
                op: CmpOp::Le,
                rhs: 5,
            },
            SmtAtom::LinearCmp {
                lhs: x.clone(),
                op: CmpOp::Ne,
                rhs: 5,
            },
        ]));

        // x >= 5 && x <= 6 && x != 5 && x != 6 => UNSAT via boundary tightening
        assert!(is_unsat(&[
            SmtAtom::LinearCmp {
                lhs: x.clone(),
                op: CmpOp::Ge,
                rhs: 5,
            },
            SmtAtom::LinearCmp {
                lhs: x.clone(),
                op: CmpOp::Le,
                rhs: 6,
            },
            SmtAtom::LinearCmp {
                lhs: x.clone(),
                op: CmpOp::Ne,
                rhs: 5,
            },
            SmtAtom::LinearCmp {
                lhs: x,
                op: CmpOp::Ne,
                rhs: 6,
            },
        ]));
    }

    #[test]
    fn test_string_length_prefix_suffix_charset_sat() {
        let s = var("s");
        let allowed = ascii_charset(b"tok_end0123456789abc");
        let atoms = vec![
            SmtAtom::StrLenCmp {
                var: s.clone(),
                op: CmpOp::Ge,
                rhs: 8,
            },
            SmtAtom::StrPrefix(s.clone(), "tok_".to_string()),
            SmtAtom::StrSuffix(s.clone(), "_end".to_string()),
            SmtAtom::StrCharset {
                var: s.clone(),
                allowed,
            },
        ];

        match solve_conjunction(&atoms) {
            SmtResult::Sat(model) => {
                let sv = model.strs.get(&s).expect("string model for s");
                assert!(sv.len() >= 8, "len >= 8, got {sv:?}");
                assert!(sv.starts_with("tok_"), "starts_with tok_, got {sv:?}");
                assert!(sv.ends_with("_end"), "ends_with _end, got {sv:?}");
                assert!(sv.bytes().all(|b| allowed[b as usize]));
            }
            other => panic!("expected Sat for string constraints, got {other:?}"),
        }

        // Overlapping prefix/suffix at exact length 7 ("tok_end"):
        let overlap_atoms = vec![
            SmtAtom::StrLenCmp {
                var: s.clone(),
                op: CmpOp::Eq,
                rhs: 7,
            },
            SmtAtom::StrPrefix(s.clone(), "tok_".to_string()),
            SmtAtom::StrSuffix(s.clone(), "_end".to_string()),
        ];
        match solve_conjunction(&overlap_atoms) {
            SmtResult::Sat(model) => {
                assert_eq!(model.strs.get(&s).map(String::as_str), Some("tok_end"));
            }
            other => panic!("expected Sat(\"tok_end\"), got {other:?}"),
        }
    }

    #[test]
    fn test_string_unsat_cases() {
        let s = var("s");

        // Incompatible prefixes: prefix("http://") && prefix("https://")
        assert!(is_unsat(&[
            SmtAtom::StrPrefix(s.clone(), "http://".to_string()),
            SmtAtom::StrPrefix(s.clone(), "https://".to_string()),
        ]));

        // Incompatible suffixes: suffix("xy") && suffix("zy")
        assert!(is_unsat(&[
            SmtAtom::StrSuffix(s.clone(), "xy".to_string()),
            SmtAtom::StrSuffix(s.clone(), "zy".to_string()),
        ]));

        // Prefix length exceeds StrLen upper bound: prefix("abcdef") && len <= 3
        assert!(is_unsat(&[
            SmtAtom::StrPrefix(s.clone(), "abcdef".to_string()),
            SmtAtom::StrLenCmp {
                var: s.clone(),
                op: CmpOp::Le,
                rhs: 3,
            },
        ]));

        // StrEq && StrNe contradiction
        assert!(is_unsat(&[
            SmtAtom::StrEq(s.clone(), "a".to_string()),
            SmtAtom::StrNe(s.clone(), "a".to_string()),
        ]));

        // Charset rejects required prefix character
        let digits = ascii_charset(b"0123456789");
        assert!(is_unsat(&[
            SmtAtom::StrPrefix(s.clone(), "abc".to_string()),
            SmtAtom::StrCharset {
                var: s.clone(),
                allowed: digits,
            },
        ]));

        // StrVarEq links length bounds across two variables: a == b && len(a) >= 10 && len(b) <= 5
        assert!(is_unsat(&[
            SmtAtom::StrVarEq(var("a"), var("b")),
            SmtAtom::StrLenCmp {
                var: var("a"),
                op: CmpOp::Ge,
                rhs: 10,
            },
            SmtAtom::StrLenCmp {
                var: var("b"),
                op: CmpOp::Le,
                rhs: 5,
            },
        ]));
    }

    #[test]
    fn test_euf_and_nullability_unsat() {
        // BoolPred contradiction
        assert!(is_unsat(&[
            SmtAtom::BoolPred {
                key: "cond".to_string(),
                val: true,
            },
            SmtAtom::BoolPred {
                key: "cond".to_string(),
                val: false,
            },
        ]));

        // VarAlias + conflicting IsNull
        assert!(is_unsat(&[
            SmtAtom::VarAlias {
                a: var("p"),
                b: var("q"),
            },
            SmtAtom::IsNull {
                var: var("p"),
                is_null: true,
            },
            SmtAtom::IsNull {
                var: var("q"),
                is_null: false,
            },
        ]));

        // Transitive VarAlias + VarNotAlias
        assert!(is_unsat(&[
            SmtAtom::VarAlias {
                a: var("p"),
                b: var("q"),
            },
            SmtAtom::VarAlias {
                a: var("q"),
                b: var("r"),
            },
            SmtAtom::VarNotAlias {
                a: var("p"),
                b: var("r"),
            },
        ]));
    }

    #[test]
    fn test_extreme_i128_overflow_safety_no_panic_no_false_unsat() {
        let x = lin_var("x");

        // x > i128::MAX overflows `rhs + 1`: must NEVER panic and NEVER emit false Unsat.
        let r1 = solve_conjunction(&[SmtAtom::LinearCmp {
            lhs: x.clone(),
            op: CmpOp::Gt,
            rhs: i128::MAX,
        }]);
        assert!(
            !matches!(r1, SmtResult::Unsat(_)),
            "must not emit false Unsat, got {r1:?}"
        );

        // x < i128::MIN overflows `rhs - 1`: must NEVER panic and NEVER emit false Unsat.
        let r2 = solve_conjunction(&[SmtAtom::LinearCmp {
            lhs: x.clone(),
            op: CmpOp::Lt,
            rhs: i128::MIN,
        }]);
        assert!(
            !matches!(r2, SmtResult::Unsat(_)),
            "must not emit false Unsat, got {r2:?}"
        );

        // x == i128::MAX is SAT with x = i128::MAX (must NOT be clamped to i64::MAX!).
        let r3 = solve_conjunction(&[SmtAtom::LinearCmp {
            lhs: x.clone(),
            op: CmpOp::Eq,
            rhs: i128::MAX,
        }]);
        assert_eq!(
            r3,
            SmtResult::Sat(SmtModel {
                ints: HashMap::from([(var("x"), i128::MAX)]),
                strs: HashMap::new(),
                bools: HashMap::new(),
            })
        );

        // x == i128::MIN is SAT with x = i128::MIN.
        let r4 = solve_conjunction(&[SmtAtom::LinearCmp {
            lhs: x.clone(),
            op: CmpOp::Eq,
            rhs: i128::MIN,
        }]);
        assert_eq!(
            r4,
            SmtResult::Sat(SmtModel {
                ints: HashMap::from([(var("x"), i128::MIN)]),
                strs: HashMap::new(),
                bools: HashMap::new(),
            })
        );

        // Large constant difference `x + i128::MAX <= i128::MIN`: must not panic or false Unsat.
        let huge = LinearExpr {
            terms: BTreeMap::from([(var("x"), 1)]),
            constant: i128::MAX,
        };
        let r5 = solve_conjunction(&[SmtAtom::LinearCmp {
            lhs: huge,
            op: CmpOp::Le,
            rhs: i128::MIN,
        }]);
        assert!(
            !matches!(r5, SmtResult::Unsat(_)),
            "must not emit false Unsat, got {r5:?}"
        );

        // Extreme huge string length request must not OOM and must not false Unsat.
        let r6 = solve_conjunction(&[SmtAtom::StrLenCmp {
            var: var("big"),
            op: CmpOp::Ge,
            rhs: 1_000_000_000,
        }]);
        assert_eq!(r6, SmtResult::Unknown);

        // `-1 * x != i128::MIN` must not panic on `i128::MIN % -1`!
        let neg_x = x.negate().unwrap();
        let r7 = solve_conjunction(&[SmtAtom::LinearCmp {
            lhs: neg_x,
            op: CmpOp::Ne,
            rhs: i128::MIN,
        }]);
        assert!(
            matches!(r7, SmtResult::Sat(_)),
            "expected Sat for -x != i128::MIN, got {r7:?}"
        );
    }

    #[test]
    fn test_cross_theory_length_linking_and_forced_overlap_unsat() {
        // StrVarEq merges prefixes across distinct variables -> UNSAT
        assert!(is_unsat(&[
            SmtAtom::StrVarEq(var("s1"), var("s2")),
            SmtAtom::StrPrefix(var("s1"), "http://".to_string()),
            SmtAtom::StrPrefix(var("s2"), "https://".to_string()),
        ]));

        // Forced-overlap exact-length contradiction: prefix("aba") && suffix("aba") && len == 4
        // (overlap of 2 requires "ba" == "ab", impossible!)
        assert!(is_unsat(&[
            SmtAtom::StrPrefix(var("s"), "aba".to_string()),
            SmtAtom::StrSuffix(var("s"), "aba".to_string()),
            SmtAtom::StrLenCmp {
                var: var("s"),
                op: CmpOp::Eq,
                rhs: 4,
            },
        ]));

        // LinearCmp coupled to `__len__s` via equality: `__len__s == a && a == 5 && prefix(s, "abcdef")` => UNSAT
        let len_s = lin_var("__len__s");
        let a = lin_var("a");
        assert!(is_unsat(&[
            SmtAtom::LinearCmp {
                lhs: len_s.sub(&a).unwrap(),
                op: CmpOp::Eq,
                rhs: 0,
            },
            SmtAtom::LinearCmp {
                lhs: a.clone(),
                op: CmpOp::Eq,
                rhs: 5,
            },
            SmtAtom::StrPrefix(var("s"), "abcdef".to_string()),
        ]));

        // Multi-var equality + disequality: `x + y == 10 && x + y != 10` => UNSAT
        let x_plus_y = lin_var("x").add(&lin_var("y")).unwrap();
        assert!(is_unsat(&[
            SmtAtom::LinearCmp {
                lhs: x_plus_y.clone(),
                op: CmpOp::Eq,
                rhs: 10,
            },
            SmtAtom::LinearCmp {
                lhs: x_plus_y,
                op: CmpOp::Ne,
                rhs: 10,
            },
        ]));
    }

    #[test]
    fn test_str_ne_and_str_var_ne_perturbation_sat() {
        // prefix(s, "a") && s != "a" => synthesizes length 2 string like "aa"
        let s = var("s");
        let atoms = vec![
            SmtAtom::StrPrefix(s.clone(), "a".to_string()),
            SmtAtom::StrNe(s.clone(), "a".to_string()),
        ];
        match solve_conjunction(&atoms) {
            SmtResult::Sat(model) => {
                let sv = &model.strs[&s];
                assert!(sv.starts_with('a') && sv != "a");
            }
            other => panic!("expected Sat for prefix+StrNe, got {other:?}"),
        }

        // a != b with same length 2 and prefix "x"
        let atoms2 = vec![
            SmtAtom::StrPrefix(var("a"), "x".to_string()),
            SmtAtom::StrPrefix(var("b"), "x".to_string()),
            SmtAtom::StrLenCmp {
                var: var("a"),
                op: CmpOp::Eq,
                rhs: 2,
            },
            SmtAtom::StrLenCmp {
                var: var("b"),
                op: CmpOp::Eq,
                rhs: 2,
            },
            SmtAtom::StrVarNe(var("a"), var("b")),
        ];
        match solve_conjunction(&atoms2) {
            SmtResult::Sat(model) => {
                assert_ne!(model.strs[&var("a")], model.strs[&var("b")]);
            }
            other => panic!("expected Sat for StrVarNe perturbation, got {other:?}"),
        }
    }
}
