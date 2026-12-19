use std::collections::HashMap;
use std::fs;
use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

use maple_nn::{
    ModelConfig, ModelWeights, TokenizerBlob, format_ast_sast_input, format_focused_ast_input,
    quantize_q8_0, write_maplenn1,
};

use super::{
    MAX_TRIAGE_SEQ_LEN, NnTriageConfig, WINDOW_RADIUS_LINES, apply_nn_triage, deduplicate_prompts,
    extract_focused_window, is_stage2_bypassed, lpt_prompt_order, score_prompts,
};
use crate::{Confidence, Finding, Location, RulePack, Severity};

fn write_temp_model(tag: &str, cls_out_b: [f32; 2]) -> PathBuf {
    let cfg = ModelConfig {
        vocab_size: 8,
        max_pos: 32,
        hidden_size: 32,
        num_layers: 0,
        num_heads: 4,
        intermediate_size: 32,
        num_labels: 2,
        padding_idx: 1,
        bos_id: 0,
        eos_id: 2,
        unk_id: 3,
        layer_norm_eps: 1e-5,
    };
    let tok = TokenizerBlob {
        vocab: vec![
            "<s>".into(),
            "<pad>".into(),
            "</s>".into(),
            "<unk>".into(),
            "lang".into(),
            "rule".into(),
            "a".into(),
            "b".into(),
        ],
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
    let bytes = write_maplenn1(&cfg, &tok, &weights).expect("write maplenn1");
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("clock")
        .as_nanos();
    let path = std::env::temp_dir().join(format!(
        "maple-nn-triage-{tag}-{}-{nanos}.maplenn",
        std::process::id()
    ));
    fs::write(&path, bytes).expect("write temp model");
    path
}

fn make_finding(path: &str, message: &str, line: u32) -> Finding {
    Finding {
        rule_id: "maple/buffer-overflow".into(),
        rule_name: "Buffer Overflow".into(),
        cwe: "CWE-120".into(),
        severity: Severity::High,
        confidence: Confidence::High,
        pack: RulePack::Sast,
        language: "c",
        location: Location {
            path: path.into(),
            start_line: line,
            start_col: 1,
            end_line: line,
            end_col: 10,
            start_byte: 0,
            end_byte: 9,
        },
        message: message.into(),
        remediation: String::new(),
        snippet: String::new(),
        trace: Vec::new(),
    }
}

#[test]
fn proven_findings_always_survive_and_inconclusive_are_triaged() {
    let mut sources = HashMap::new();
    sources.insert(
        "vuln.c".into(),
        (
            "void f(char *s) { char b[8]; strcpy(b, s); }\n".into(),
            "c".into(),
        ),
    );

    // High-probability model tags inconclusive findings and leaves proven findings intact.
    let high_model = write_temp_model("high", [-10.0, 10.0]);
    let mut findings = vec![
        make_finding("vuln.c", "Overflow [Maple-VM witness: len=16]", 1),
        make_finding("vuln.c", "Potential overflow", 1),
        make_finding("missing.c", "No source context", 1),
    ];
    let stats = apply_nn_triage(
        &mut findings,
        &sources,
        &NnTriageConfig {
            model_path: high_model.clone(),
            threshold: 0.50,
        },
    )
    .expect("high triage");
    let _ = fs::remove_file(&high_model);
    assert_eq!(stats.proven_kept, 1);
    assert_eq!(stats.nn_kept, 1);
    assert_eq!(stats.nn_filtered, 0);
    assert_eq!(stats.nn_unmatched, 1);
    assert_eq!(findings.len(), 3);
    assert!(findings[0].message.contains("[Maple-VM witness: len=16]"));
    assert!(!findings[0].message.contains("[Maple-NN:"));
    assert!(findings[1].message.contains("[Maple-NN: p="));
    assert!(!findings[2].message.contains("[Maple-NN:"));

    // Low-probability model with threshold 0.99 filters inconclusive while preserving proven.
    let low_model = write_temp_model("low", [10.0, -10.0]);
    let mut findings = vec![
        make_finding("vuln.c", "Overflow [Maple-VM witness: len=16]", 1),
        make_finding("vuln.c", "Likely false positive", 1),
    ];
    let stats = apply_nn_triage(
        &mut findings,
        &sources,
        &NnTriageConfig {
            model_path: low_model.clone(),
            threshold: 0.99,
        },
    )
    .expect("low triage");
    let _ = fs::remove_file(&low_model);
    assert_eq!(stats.proven_kept, 1);
    assert_eq!(stats.nn_kept, 0);
    assert_eq!(stats.nn_filtered, 1);
    assert_eq!(findings.len(), 1);
    assert!(findings[0].message.contains("[Maple-VM witness: len=16]"));
}

#[test]
fn extract_focused_window_marks_exact_line_trims_blanks_and_clamps() {
    assert_eq!(MAX_TRIAGE_SEQ_LEN, 256);
    assert_eq!(WINDOW_RADIUS_LINES, 14);
    assert_eq!(extract_focused_window("", 1, WINDOW_RADIUS_LINES), "");

    let src_40 = (1..=40)
        .map(|n| format!("int v{n} = {n};\n"))
        .collect::<String>();
    let win = extract_focused_window(&src_40, 20, WINDOW_RADIUS_LINES);
    let win_lines: Vec<&str> = win.lines().collect();
    assert_eq!(win_lines.len(), 29);
    assert_eq!(win_lines[0], "int v6 = 6;");
    assert_eq!(win_lines[14], ">>> int v20 = 20;");
    assert_eq!(win_lines[28], "int v34 = 34;");
    assert_eq!(
        win_lines.iter().filter(|l| l.starts_with(">>> ")).count(),
        1
    );

    // Same file, two distinct sinks get distinct focused windows.
    let multi_sink = "void f(char *buf, char *s) {\n    snprintf(buf, 64, \"%s\", s);\n    fopen(buf, \"r\");\n}\n";
    let w_snprintf = extract_focused_window(multi_sink, 2, WINDOW_RADIUS_LINES);
    let w_fopen = extract_focused_window(multi_sink, 3, WINDOW_RADIUS_LINES);
    assert_ne!(w_snprintf, w_fopen);
    assert!(w_snprintf.contains(">>>     snprintf(buf, 64, \"%s\", s);"));
    assert!(w_fopen.contains(">>>     fopen(buf, \"r\");"));

    // Out-of-range lines clamp safely to first and last lines.
    let small = "first();\nsecond();\nthird();\n";
    assert_eq!(
        extract_focused_window(small, 0, WINDOW_RADIUS_LINES),
        ">>> first();\nsecond();\nthird();\n"
    );
    assert_eq!(
        extract_focused_window(small, 999, WINDOW_RADIUS_LINES),
        "first();\nsecond();\n>>> third();\n"
    );

    // Leading/trailing blank lines are trimmed while keeping marker on a blank flagged line.
    let blanks = "\n\n  \nalpha();\nbeta();\n\n\t\n";
    assert_eq!(
        extract_focused_window(blanks, 4, WINDOW_RADIUS_LINES),
        ">>> alpha();\nbeta();\n"
    );
    let blank_center = "\n   \n\t\n";
    assert_eq!(extract_focused_window(blank_center, 2, 1), ">>>    \n");
}

#[test]
fn prompt_deduplication_scores_identical_prompts_once_and_tags_all() {
    let mut sources = HashMap::new();
    sources.insert(
        "dup.c".into(),
        (
            "void f(char *s) {\n    char b[8];\n    strcpy(b, s);\n    fopen(b, \"r\");\n}\n"
                .into(),
            "c".into(),
        ),
    );

    let mut rule_b = make_finding("dup.c", "Same claim family, same line", 3);
    rule_b.rule_id = "maple/oob-read".into();
    let mut findings = vec![
        make_finding("dup.c", "First overflow", 3),
        make_finding("dup.c", "Duplicate overflow", 3),
        rule_b,
        make_finding("dup.c", "Different line", 4),
        make_finding("dup.c", "Proven [Maple-VM witness: len=16]", 3),
        make_finding("missing.c", "No source", 1),
    ];

    let (unique_prompts, slots, is_proven) = deduplicate_prompts(&findings, &sources);
    assert_eq!(unique_prompts.len(), 2);
    assert_eq!(slots, vec![Some(0), Some(0), Some(0), Some(1), None, None]);
    assert_eq!(is_proven, vec![false, false, false, false, true, false]);
    assert!(unique_prompts[0].contains(">>>     strcpy(b, s);"));
    assert!(unique_prompts[1].contains(">>>     fopen(b, \"r\");"));

    // End-to-end triage tags all duplicate findings with the same probability score.
    let model = write_temp_model("dedup", [-10.0, 10.0]);
    let stats = apply_nn_triage(
        &mut findings,
        &sources,
        &NnTriageConfig {
            model_path: model.clone(),
            threshold: 0.50,
        },
    )
    .expect("dedup triage");
    let _ = fs::remove_file(&model);

    assert_eq!(stats.total, 6);
    assert_eq!(stats.proven_kept, 1);
    assert_eq!(stats.nn_kept, 4);
    assert_eq!(stats.nn_filtered, 0);
    assert_eq!(stats.nn_unmatched, 1);
    let tag_0 = findings[0]
        .message
        .split("[Maple-NN:")
        .nth(1)
        .expect("tag0");
    let tag_1 = findings[1]
        .message
        .split("[Maple-NN:")
        .nth(1)
        .expect("tag1");
    let tag_2 = findings[2]
        .message
        .split("[Maple-NN:")
        .nth(1)
        .expect("tag2");
    let tag_3 = findings[3]
        .message
        .split("[Maple-NN:")
        .nth(1)
        .expect("tag3");
    assert_eq!(tag_0, tag_1);
    assert_eq!(tag_0, tag_2);
    assert_eq!(tag_0, tag_3);
    assert!(!findings[4].message.contains("[Maple-NN:"));
    assert!(!findings[5].message.contains("[Maple-NN:"));
}

#[test]
fn format_focused_ast_input_preserves_ast_counts() {
    let code = "int f(char *s) {\n    char b[64];\n    if (s == NULL) { return 0; }\n    for (int i = 0; i < sizeof(b); i++) { snprintf(b, sizeof(b), \"%s\", s); }\n    return 1;\n}\n";
    let plain = format_ast_sast_input("c", "maple/buffer-overflow", code);
    let plain_header = plain.lines().next().expect("header");

    let focused = format_focused_ast_input("c", "maple/buffer-overflow", code, Some(4));
    let focused_header = focused.lines().next().expect("focused header");
    assert_eq!(focused_header, plain_header);
    assert!(focused.contains(">>>     for (int i = 0; i < sizeof(b); i++)"));

    let manual = code.replace("    for (int i = 0;", ">>>     for (int i = 0;");
    assert_eq!(
        focused,
        format_ast_sast_input("c", "maple/buffer-overflow", &manual)
    );
    assert_eq!(
        format_focused_ast_input("c", "maple/buffer-overflow", code, None),
        plain
    );
    assert_eq!(
        format_focused_ast_input("c", "maple/buffer-overflow", code, Some(0)),
        plain
    );
    assert_eq!(
        format_focused_ast_input("c", "maple/buffer-overflow", code, Some(99)),
        plain
    );
}

#[test]
fn lpt_prompt_order_and_parallel_work_stealing_are_deterministic() {
    let prompts = vec![
        "short".to_string(),
        "x".repeat(400),
        "medium length prompt".to_string(),
        "y".repeat(400),
        "a".to_string(),
        "z".repeat(120),
        "b".to_string(),
        "w".repeat(800),
    ];
    let order = lpt_prompt_order(&prompts);
    assert_eq!(order, vec![7, 1, 3, 5, 2, 0, 4, 6]);
    for pair in order.windows(2) {
        assert!(prompts[pair[0]].len() >= prompts[pair[1]].len());
    }

    let model_path = write_temp_model("parallel_lpt", [-2.0, 2.0]);
    let model = maple_nn::MapleNnModel::from_file(&model_path).expect("load model");
    let many_prompts: Vec<String> = (0..20)
        .map(|i| {
            let body = "a b ".repeat((i % 5) * 15 + 1);
            format_ast_sast_input("c", "maple/buffer-overflow", &body)
        })
        .collect();
    let parallel_scores = score_prompts(&model, 32, &many_prompts).expect("parallel scores");
    let mut seq_scratch = model.new_scratch(32);
    let seq_scores: Vec<f32> = many_prompts
        .iter()
        .map(|p| {
            model
                .classify_text(p, &mut seq_scratch)
                .expect("seq classify")
                .prob_vuln
        })
        .collect();
    let _ = fs::remove_file(&model_path);

    assert_eq!(parallel_scores.len(), seq_scores.len());
    for (p, s) in parallel_scores.iter().zip(seq_scores.iter()) {
        assert_eq!(p.to_bits(), s.to_bits());
    }
}

#[test]
fn telemetry_and_stage2_bypass_preserve_proofs_and_p1_rules() {
    let mut sources = HashMap::new();
    sources.insert(
        "t.c".into(),
        ("void f(int *p) { *p = 1; }\n".into(), "c".into()),
    );
    let model_path = write_temp_model("telemetry", [-1.0, 3.0]);
    let mut sqli = make_finding("t.c", "SQL injection", 1);
    sqli.rule_id = "maple/sqli".into();
    let mut imp_init = make_finding("t.c", "Improper init", 1);
    imp_init.rule_id = "maple/improper-init".into();
    let mut findings = vec![
        sqli,
        imp_init,
        make_finding("t.c", "VM [Maple-VM witness: x=1]", 1),
        make_finding("t.c", "NI [Maple-VM non-interfering]", 1),
        make_finding("t.c", "SMT Maple-CEGAR witness: max > ty_max", 1),
        make_finding("t.c", "Diff benign vs attack=payload", 1),
    ];
    let stats = apply_nn_triage(
        &mut findings,
        &sources,
        &NnTriageConfig {
            model_path: model_path.clone(),
            threshold: 0.5,
        },
    )
    .expect("triage");
    let _ = fs::remove_file(&model_path);

    assert_eq!(stats.total, 6);
    assert_eq!(stats.unique_prompts, 1);
    assert_eq!(stats.proven_kept, 5);
    assert_eq!(stats.nn_kept, 1);
    assert_eq!(stats.nn_filtered, 0);
    assert!(stats.avg_ms_per_prompt().is_finite());
    let line = stats.format_telemetry();
    assert!(line.contains("1 unique prompt(s)"));
    assert!(line.contains("proven_kept=5"));
    assert!(line.contains("nn_kept=1"));
    assert!(line.contains("nn_filtered=0"));

    assert!(!is_stage2_bypassed("maple/improper-init", "uninit buf"));
    assert!(!is_stage2_bypassed("maple/wrong-return-check", "unchecked"));
    assert!(!is_stage2_bypassed(
        "maple/unchecked-return",
        "discarded return"
    ));
    assert!(is_stage2_bypassed(
        "maple/unchecked-return",
        "discarded [Maple-VM witness: x=1]"
    ));
    assert!(is_stage2_bypassed(
        "maple/unchecked-return",
        "discarded [Maple-VM non-interfering]"
    ));
    assert!(is_stage2_bypassed(
        "maple/unchecked-return",
        "discarded Maple-CEGAR witness: err"
    ));
    assert!(is_stage2_bypassed(
        "maple/unchecked-return",
        "discarded vs attack=payload"
    ));
    assert!(is_stage2_bypassed("maple/sqli", "tainted query"));
    assert!(is_stage2_bypassed("maple/cmdi", "tainted cmd"));
    assert!(is_stage2_bypassed("maple/xss", "tainted html"));
    assert!(is_stage2_bypassed("maple/format-string", "tainted fmt"));
    assert!(is_stage2_bypassed("maple/weak-cipher", "des"));
    assert!(is_stage2_bypassed("maple/hardcoded-secret", "secret"));
    assert!(is_stage2_bypassed("maple/missing-authz", "missing role"));
    assert!(is_stage2_bypassed(
        "maple/swapped-arguments",
        "swapped args"
    ));
    assert!(is_stage2_bypassed(
        "maple/insecure-credentials",
        "plaintext password"
    ));
}

#[test]
fn apply_to_files_populates_scan_stats_telemetry() {
    let model_path = write_temp_model("stats_wire", [-1.0, 3.0]);
    let scanner = crate::Scanner::new(crate::ScanConfig {
        nn_triage: Some(NnTriageConfig {
            model_path: model_path.clone(),
            threshold: 0.5,
        }),
        ..crate::ScanConfig::default()
    });
    let report = scanner
        .scan_in_memory(&[("clean.c".into(), "c", "int f(void) { return 0; }\n".into())])
        .expect("scan with nn triage");
    let _ = fs::remove_file(&model_path);

    let ts = report
        .stats
        .nn_triage_stats
        .as_ref()
        .expect("nn_triage_stats populated");
    assert_eq!(ts.total, 0);
    assert!(ts.format_telemetry().starts_with("Maple-NN triage: "));
    assert!(report.stats.nn_discover_stats.is_none());
}
