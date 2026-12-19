use std::fs;
use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

use maple_nn::{ModelConfig, ModelWeights, TokenizerBlob, quantize_q8_0, write_maplenn1};

use super::{
    DISCOVERY_CLASSES, MAX_DISCOVER_SEQ_LEN, NnDiscoverConfig, NnDiscoverStats, apply_nn_discover,
    classify_batch, first_executable_location, lpt_work_order,
};
use crate::{Confidence, Finding, Location, RulePack, ScanConfig, Scanner, Severity};

fn write_temp_discover_model(tag: &str, cls_out_b: [f32; 12]) -> PathBuf {
    let cfg = ModelConfig {
        vocab_size: 8,
        max_pos: 32,
        hidden_size: 32,
        num_layers: 0,
        num_heads: 4,
        intermediate_size: 32,
        num_labels: 12,
        padding_idx: 1,
        bos_id: 0,
        eos_id: 2,
        unk_id: 3,
        layer_norm_eps: 1e-5,
    };
    let tok = TokenizerBlob {
        vocab: ["<s>", "<pad>", "</s>", "<unk>", "int", "char", "a", "b"]
            .into_iter()
            .map(String::from)
            .collect(),
        merges: Vec::new(),
    };
    let h = cfg.hidden_size;
    let weights = ModelWeights {
        word_embeddings: quantize_q8_0(&vec![0.0; cfg.vocab_size * h], cfg.vocab_size, h)
            .expect("q8 word"),
        position_embeddings: vec![0.0; cfg.max_pos * h],
        token_type_embeddings: vec![0.0; h],
        emb_ln_w: vec![1.0; h],
        emb_ln_b: vec![0.0; h],
        layers: Vec::new(),
        cls_dense_w: quantize_q8_0(&vec![0.0; h * h], h, h).expect("q8 cls"),
        cls_dense_b: vec![0.0; h],
        cls_out_w: vec![0.0; cfg.num_labels * h],
        cls_out_b: cls_out_b.to_vec(),
    };
    let bytes = write_maplenn1(&cfg, &tok, &weights).expect("write 12-class maplenn");
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("clock")
        .as_nanos();
    let path = std::env::temp_dir().join(format!(
        "maple-nn-discover-{tag}-{}-{nanos}.maplenn",
        std::process::id()
    ));
    fs::write(&path, bytes).expect("write temp discover model");
    path
}

fn run_case(
    tag: &str,
    bias: [f32; 12],
    threshold: f32,
    findings: &mut Vec<Finding>,
    files: &[(&str, &'static str, &str)],
) -> NnDiscoverStats {
    let model = write_temp_discover_model(tag, bias);
    let cfg = NnDiscoverConfig {
        model_path: model.clone(),
        threshold,
    };
    let stats = apply_nn_discover(findings, files, &cfg).expect("apply_nn_discover");
    let _ = fs::remove_file(&model);
    stats
}

fn make_finding(path: &str, rule_id: &str) -> Finding {
    Finding {
        rule_id: rule_id.into(),
        rule_name: "Existing".into(),
        cwe: "CWE-125".into(),
        severity: Severity::High,
        confidence: Confidence::High,
        pack: RulePack::Sast,
        language: "c",
        location: Location {
            path: path.into(),
            start_line: 3,
            start_col: 1,
            end_line: 3,
            end_col: 10,
            start_byte: 0,
            end_byte: 9,
        },
        message: "Stage 1 finding".into(),
        remediation: String::new(),
        snippet: String::new(),
        trace: Vec::new(),
    }
}

#[test]
fn safe_class_emits_zero_findings() {
    let mut bias = [-5.0_f32; 12];
    bias[0] = 6.0;
    let mut findings = Vec::new();
    let files = [(
        "clean.c",
        "c",
        "#include <stdio.h>\nint main(void) { return 0; }\n",
    )];
    let stats = run_case("safe", bias, 0.50, &mut findings, &files);
    assert_eq!((DISCOVERY_CLASSES.len(), MAX_DISCOVER_SEQ_LEN), (12, 256));
    assert_eq!((stats.safe_predictions, stats.findings_emitted), (1, 0));
    assert!(findings.is_empty());
}

#[test]
fn high_confidence_memory_bounds_emits_buffer_overflow_at_exec_line() {
    let mut bias = [-5.0_f32; 12];
    bias[5] = 6.0; // memory_bounds -> maple/buffer-overflow (CWE-787)
    let src = "// header\n/* block\n   comment */\n#include <string.h>\nvoid f(char *s) { char b[4]; memcpy(b, s, 8); }\n";
    let mut findings = Vec::new();
    let stats = run_case("bounds", bias, 0.80, &mut findings, &[("mem.c", "c", src)]);
    assert_eq!((stats.findings_emitted, findings.len()), (1, 1));
    let f = &findings[0];
    assert_eq!(
        (
            f.rule_id.as_str(),
            f.cwe.as_str(),
            f.severity,
            f.location.start_line
        ),
        ("maple/buffer-overflow", "CWE-787", Severity::Critical, 5)
    );
    assert!(
        f.message.starts_with(
            "Neural AST discovery: potential memory_bounds (CWE-787) [Maple-NN-Discover: class=memory_bounds, p="
        ),
        "unexpected message: {}",
        f.message
    );
}

#[test]
fn below_threshold_discovery_emits_zero_findings() {
    let mut bias = [0.0_f32; 12];
    bias[5] = 1.0; // ~0.20 prob across 12 classes, well below 0.80
    let mut findings = Vec::new();
    let stats = run_case(
        "lowprob",
        bias,
        0.80,
        &mut findings,
        &[("maybe.c", "c", "int g(int x) { return x + 1; }\n")],
    );
    assert_eq!((stats.below_threshold, stats.findings_emitted), (1, 0));
    assert!(findings.is_empty());
}

#[test]
fn existing_stage1_claim_family_is_not_duplicated() {
    let mut bias = [-5.0_f32; 12];
    bias[5] = 6.0;
    let mut findings = vec![make_finding("dup.c", "maple/oob-read")];
    let files = [
        ("dup.c", "c", "int a(int *p) { return p[10]; }\n"),
        ("other.c", "c", "int b(int *p) { return p[10]; }\n"),
    ];
    let stats = run_case("dedup", bias, 0.80, &mut findings, &files);
    assert_eq!(
        (stats.skipped_existing_claim, stats.findings_emitted),
        (1, 1)
    );
    assert_eq!(findings.len(), 2);
    assert_eq!(findings[1].location.path, "other.c");
    assert_eq!(findings[1].rule_id, "maple/buffer-overflow");
}

#[test]
fn standalone_scanner_runs_discovery_without_triage() {
    let mut bias = [-5.0_f32; 12];
    bias[11] = 6.0; // crypto_auth -> maple/weak-crypto (fallback metadata lookup)
    let model = write_temp_discover_model("standalone", bias);
    let scanner = Scanner::new(ScanConfig {
        nn_discover: Some(NnDiscoverConfig {
            model_path: model.clone(),
            threshold: 0.80,
        }),
        ..ScanConfig::default()
    });
    let report = scanner
        .scan_in_memory(&[(
            "auth.c".into(),
            "c",
            "int verify(void) { return 1; }\n".into(),
        )])
        .expect("standalone discover scan");
    let _ = fs::remove_file(&model);

    assert_eq!(
        first_executable_location("a.c", "/* c */ int x = 1;\n")
            .0
            .start_line,
        1
    );
    let ds = report
        .stats
        .nn_discover_stats
        .as_ref()
        .expect("nn_discover_stats populated");
    assert_eq!(ds.files_scanned, 1);
    assert_eq!(ds.prompts_evaluated, 1);
    assert_eq!(ds.findings_emitted, 1);
    assert!(ds.format_telemetry().starts_with("Maple-NN discover: "));
    assert!(report.stats.nn_triage_stats.is_none());
    assert!(report.findings.iter().any(|f| {
        f.rule_id == "maple/weak-crypto"
            && f.cwe == "CWE-327"
            && f.severity == Severity::High
            && f.message
                .contains("[Maple-NN-Discover: class=crypto_auth, p=")
    }));
}

#[test]
fn lpt_work_order_and_parallel_discovery_match_sequential() {
    let work = vec![
        (0, "tiny".to_string()),
        (1, "x".repeat(300)),
        (2, "mid len".to_string()),
        (3, "y".repeat(300)),
        (4, "z".repeat(600)),
    ];
    assert_eq!(lpt_work_order(&work), vec![4, 1, 3, 2, 0]);

    let mut bias = [-2.0_f32; 12];
    bias[5] = 4.0;
    let model_path = write_temp_discover_model("parallel_lpt", bias);
    let model = maple_nn::MapleNnModel::from_file(&model_path).expect("load discover model");
    let batch: Vec<(usize, String)> = (0..16)
        .map(|i| {
            let src = "int a = 1; ".repeat((i % 4) * 12 + 1);
            (i, maple_nn::format_discover_ast_input("c", &src))
        })
        .collect();
    let parallel = classify_batch(&model, 32, &batch).expect("parallel discover");
    let mut sc = model.new_scratch(32);
    let sequential: Vec<(usize, f32)> = batch
        .iter()
        .map(|(_, p)| {
            let res = model.classify_text(p, &mut sc).expect("seq discover");
            let prob = res.class_probs().get(res.label).copied().unwrap_or(0.0);
            (res.label, prob)
        })
        .collect();
    let _ = fs::remove_file(&model_path);

    assert_eq!(parallel.len(), sequential.len());
    for ((pl, pp), (sl, sp)) in parallel.iter().zip(sequential.iter()) {
        assert_eq!(pl, sl);
        assert_eq!(pp.to_bits(), sp.to_bits());
    }

    let stats = NnDiscoverStats {
        files_scanned: 16,
        prompts_evaluated: 16,
        elapsed_ms: 8,
        findings_emitted: 2,
        safe_predictions: 14,
        below_threshold: 0,
        skipped_existing_claim: 0,
    };
    assert!((stats.avg_ms_per_prompt() - 0.5).abs() < 1e-9);
    let line = stats.format_telemetry();
    assert!(line.contains("16 prompt(s) in 8 ms"));
    assert!(line.contains("emitted=2"));
}
