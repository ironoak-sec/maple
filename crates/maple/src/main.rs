//! Maple CLI — zero-dependency, assembly-powered polyglot SAST engine built on Ironoak.

#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;
use std::str::FromStr;

use maple::sarif::{format_json, format_sarif, format_text, push_json_str};
use maple::{
    DEFAULT_DISCOVER_THRESHOLD, NnDiscoverConfig, NnTriageConfig, RulePack, ScanConfig, Scanner,
    Severity, VERSION, builtin_rules,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OutputFormat {
    Text,
    Json,
    Sarif,
}

impl FromStr for OutputFormat {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s.trim().to_ascii_lowercase().as_str() {
            "text" | "txt" => Ok(Self::Text),
            "json" => Ok(Self::Json),
            "sarif" => Ok(Self::Sarif),
            other => Err(format!(
                "invalid format '{other}'; expected one of: text, json, sarif"
            )),
        }
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
        print_usage();
        return ExitCode::SUCCESS;
    }

    match args[0].as_str() {
        "scan" => run_scan(&args[1..]),
        "rules" => run_rules(&args[1..]),
        "version" | "--version" | "-V" => {
            println!("maple {VERSION} (ironoak assembly SAST runtime)");
            ExitCode::SUCCESS
        }
        "help" | "--help" | "-h" => {
            print_usage();
            ExitCode::SUCCESS
        }
        other => {
            eprintln!("error: unknown subcommand '{other}'\n");
            print_usage();
            ExitCode::from(2)
        }
    }
}

fn run_scan(args: &[String]) -> ExitCode {
    let mut target = PathBuf::from(".");
    let mut target_set = false;
    let mut format = OutputFormat::Text;
    let mut output_path: Option<PathBuf> = None;
    let mut languages: Vec<String> = Vec::new();
    let mut packs: Vec<RulePack> = Vec::new();
    let mut ioq_rules: Vec<PathBuf> = Vec::new();
    let mut min_severity = Severity::Info;
    let mut fail_on: Option<Severity> = None;
    let mut max_workers: usize = 0;
    let mut nn_model: Option<PathBuf> = None;
    let mut nn_threshold: f32 = 0.50;
    let mut nn_discover_model: Option<PathBuf> = None;
    let mut nn_discover_threshold: f32 = DEFAULT_DISCOVER_THRESHOLD;
    let mut verbose = false;

    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        match arg {
            "-h" | "--help" => {
                print_scan_usage();
                return ExitCode::SUCCESS;
            }
            "-f" | "--format" => {
                let Some(val) = args.get(i + 1) else {
                    eprintln!("error: {arg} requires a value (text|json|sarif)");
                    return ExitCode::from(2);
                };
                match OutputFormat::from_str(val) {
                    Ok(f) => format = f,
                    Err(e) => {
                        eprintln!("error: {e}");
                        return ExitCode::from(2);
                    }
                }
                i += 2;
            }
            "-o" | "--output" => {
                let Some(val) = args.get(i + 1) else {
                    eprintln!("error: {arg} requires an output file path");
                    return ExitCode::from(2);
                };
                output_path = Some(PathBuf::from(val));
                i += 2;
            }
            "--lang" | "--language" | "--languages" => {
                let Some(val) = args.get(i + 1) else {
                    eprintln!("error: {arg} requires a comma-separated language list");
                    return ExitCode::from(2);
                };
                for item in val.split(',') {
                    let trimmed = item.trim();
                    if !trimmed.is_empty() {
                        languages.push(trimmed.to_string());
                    }
                }
                i += 2;
            }
            "--pack" | "--packs" => {
                let Some(val) = args.get(i + 1) else {
                    eprintln!("error: {arg} requires a pack name (sast|aws-cdk|dockerfile|iac)");
                    return ExitCode::from(2);
                };
                for item in val.split(',') {
                    let trimmed = item.trim();
                    if trimmed.is_empty() {
                        continue;
                    }
                    match RulePack::from_str(trimmed) {
                        Ok(p) => {
                            if !packs.contains(&p) {
                                packs.push(p);
                            }
                        }
                        Err(e) => {
                            eprintln!("error: {e}");
                            return ExitCode::from(2);
                        }
                    }
                }
                i += 2;
            }
            "--rules" => {
                let Some(val) = args.get(i + 1) else {
                    eprintln!("error: --rules requires a path to a .ioq file");
                    return ExitCode::from(2);
                };
                ioq_rules.push(PathBuf::from(val));
                i += 2;
            }
            "--min-severity" => {
                let Some(val) = args.get(i + 1) else {
                    eprintln!("error: --min-severity requires a severity level");
                    return ExitCode::from(2);
                };
                match Severity::from_str(val) {
                    Ok(s) => min_severity = s,
                    Err(e) => {
                        eprintln!("error: {e}");
                        return ExitCode::from(2);
                    }
                }
                i += 2;
            }
            "--fail-on" => {
                let Some(val) = args.get(i + 1) else {
                    eprintln!("error: --fail-on requires a severity level");
                    return ExitCode::from(2);
                };
                match Severity::from_str(val) {
                    Ok(s) => fail_on = Some(s),
                    Err(e) => {
                        eprintln!("error: {e}");
                        return ExitCode::from(2);
                    }
                }
                i += 2;
            }
            "--workers" | "-j" => {
                let Some(val) = args.get(i + 1) else {
                    eprintln!("error: {arg} requires a non-negative integer");
                    return ExitCode::from(2);
                };
                match val.parse::<usize>() {
                    Ok(n) => max_workers = n,
                    Err(_) => {
                        eprintln!("error: invalid worker count '{val}'");
                        return ExitCode::from(2);
                    }
                }
                i += 2;
            }
            "--nn-model" => {
                let Some(val) = args.get(i + 1) else {
                    eprintln!("error: --nn-model requires a path to a .maplenn file");
                    return ExitCode::from(2);
                };
                nn_model = Some(PathBuf::from(val));
                i += 2;
            }
            "--nn-threshold" => {
                let Some(val) = args.get(i + 1) else {
                    eprintln!("error: --nn-threshold requires a float in [0.0, 1.0]");
                    return ExitCode::from(2);
                };
                match val.parse::<f32>() {
                    Ok(t) if t.is_finite() && (0.0..=1.0).contains(&t) => nn_threshold = t,
                    _ => {
                        eprintln!("error: invalid --nn-threshold '{val}'; expected [0.0, 1.0]");
                        return ExitCode::from(2);
                    }
                }
                i += 2;
            }
            "--nn-discover-model" => {
                let Some(val) = args.get(i + 1) else {
                    eprintln!("error: --nn-discover-model requires a path to a .maplenn file");
                    return ExitCode::from(2);
                };
                nn_discover_model = Some(PathBuf::from(val));
                i += 2;
            }
            "--nn-discover-threshold" => {
                let Some(val) = args.get(i + 1) else {
                    eprintln!("error: --nn-discover-threshold requires a float in [0.0, 1.0]");
                    return ExitCode::from(2);
                };
                match val.parse::<f32>() {
                    Ok(t) if t.is_finite() && (0.0..=1.0).contains(&t) => nn_discover_threshold = t,
                    _ => {
                        eprintln!(
                            "error: invalid --nn-discover-threshold '{val}'; expected [0.0, 1.0]"
                        );
                        return ExitCode::from(2);
                    }
                }
                i += 2;
            }
            "-v" | "--verbose" => {
                verbose = true;
                i += 1;
            }
            other if other.starts_with('-') => {
                eprintln!("error: unknown option '{other}'");
                return ExitCode::from(2);
            }
            positional => {
                if target_set {
                    eprintln!("error: unexpected extra positional argument '{positional}'");
                    return ExitCode::from(2);
                }
                target = PathBuf::from(positional);
                target_set = true;
                i += 1;
            }
        }
    }

    let config = ScanConfig {
        languages: if languages.is_empty() {
            None
        } else {
            Some(languages)
        },
        packs,
        ioq_rules,
        min_severity,
        max_workers,
        nn_triage: nn_model.map(|model_path| NnTriageConfig {
            model_path,
            threshold: nn_threshold,
        }),
        nn_discover: nn_discover_model.map(|model_path| NnDiscoverConfig {
            model_path,
            threshold: nn_discover_threshold,
        }),
        ..ScanConfig::default()
    };

    let scanner = Scanner::new(config);
    let report = match scanner.scan_path(&target) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    };

    if verbose {
        if let Some(ref ts) = report.stats.nn_triage_stats {
            eprintln!("{}", ts.format_telemetry());
        }
        if let Some(ref ds) = report.stats.nn_discover_stats {
            eprintln!("{}", ds.format_telemetry());
        }
    }

    let rendered = match format {
        OutputFormat::Text => format_text(&report),
        OutputFormat::Json => format_json(&report),
        OutputFormat::Sarif => format_sarif(&report),
    };

    if let Some(ref out_file) = output_path {
        if let Some(parent) = out_file.parent()
            && !parent.as_os_str().is_empty()
            && let Err(e) = fs::create_dir_all(parent)
        {
            eprintln!(
                "error: failed to create parent directory '{}': {e}",
                parent.display()
            );
            return ExitCode::from(2);
        }
        if let Err(e) = fs::write(out_file, &rendered) {
            eprintln!("error: failed to write '{}': {e}", out_file.display());
            return ExitCode::from(2);
        }
    } else {
        print!("{rendered}");
    }

    if let Some(threshold) = fail_on
        && report.exceeds_threshold(threshold)
    {
        return ExitCode::FAILURE;
    }

    ExitCode::SUCCESS
}

fn run_rules(args: &[String]) -> ExitCode {
    let mut filter_pack: Option<RulePack> = None;
    let mut as_json = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                println!(
                    "Usage: maple rules [--pack sast|aws-cdk|dockerfile|iac] [--format text|json]"
                );
                return ExitCode::SUCCESS;
            }
            "--pack" => {
                let Some(val) = args.get(i + 1) else {
                    eprintln!("error: --pack requires a value");
                    return ExitCode::from(2);
                };
                match RulePack::from_str(val) {
                    Ok(p) => filter_pack = Some(p),
                    Err(e) => {
                        eprintln!("error: {e}");
                        return ExitCode::from(2);
                    }
                }
                i += 2;
            }
            "-f" | "--format" => {
                let Some(val) = args.get(i + 1) else {
                    eprintln!("error: --format requires text or json");
                    return ExitCode::from(2);
                };
                as_json = val.eq_ignore_ascii_case("json");
                i += 2;
            }
            other => {
                eprintln!("error: unknown option '{other}'");
                return ExitCode::from(2);
            }
        }
    }

    let rules: Vec<_> = builtin_rules()
        .into_iter()
        .filter(|r| filter_pack.is_none_or(|p| r.pack == p))
        .collect();

    if as_json {
        let mut out = String::from("[\n");
        for (idx, r) in rules.iter().enumerate() {
            if idx > 0 {
                out.push_str(",\n");
            }
            out.push_str("  {\"id\": ");
            push_json_str(&mut out, r.id);
            out.push_str(", \"pack\": ");
            push_json_str(&mut out, r.pack.as_str());
            out.push_str(", \"severity\": ");
            push_json_str(&mut out, r.severity.as_str());
            out.push_str(", \"cwe\": ");
            push_json_str(&mut out, r.cwe);
            out.push_str(", \"name\": ");
            push_json_str(&mut out, r.name);
            out.push('}');
        }
        out.push_str("\n]\n");
        print!("{out}");
    } else {
        println!(
            "{:<28} {:<11} {:<9} {:<9} TITLE",
            "RULE ID", "PACK", "SEVERITY", "CWE"
        );
        println!("{}", "-".repeat(92));
        for r in &rules {
            println!(
                "{:<28} {:<11} {:<9} {:<9} {}",
                r.id,
                r.pack.as_str(),
                r.severity.as_str(),
                r.cwe,
                r.name
            );
        }
        println!("\nTotal built-in rules: {}", rules.len());
    }

    ExitCode::SUCCESS
}

fn print_usage() {
    println!(
        "Maple v{VERSION} — zero-dependency, assembly-powered polyglot SAST engine built on Ironoak

USAGE:
    maple <COMMAND> [OPTIONS]

COMMANDS:
    scan [PATH]     Scan a file or directory for security vulnerabilities
    rules           List built-in SAST, AWS CDK v2, Dockerfile, and IaC rules
    version         Print version information
    help            Show this help message

Run `maple scan --help` for scan options."
    );
}

fn print_scan_usage() {
    println!(
        "USAGE:
    maple scan [PATH] [OPTIONS]

ARGS:
    [PATH]                          Target file or directory (default: .)

OPTIONS:
    -f, --format <FORMAT>           Output format: text | json | sarif (default: text)
    -o, --output <FILE>             Write report to FILE instead of stdout
    --lang <LANGS>                  Comma-separated language filter (e.g. python,typescript)
    --pack <PACKS>                  Comma-separated packs: sast | aws-cdk | dockerfile | iac
    --rules <FILE.ioq>              Load custom Ironoak .ioq rule file (repeatable)
    --min-severity <LEVEL>          Minimum severity: info | low | medium | high | critical
    --fail-on <LEVEL>               Exit non-zero if any finding is >= LEVEL
    -j, --workers <N>               Maximum worker threads (0 = auto)
    --nn-model <FILE.maplenn>       Optional pure-assembly MAPLENN1 triage model
    --nn-threshold <FLOAT>          Minimum NN probability in [0.0, 1.0] (default: 0.50)
    --nn-discover-model <FILE.maplenn> Optional 12-class MAPLENN2 AST discovery model
    --nn-discover-threshold <FLOAT> Minimum discovery prob in [0.0, 1.0] (default: 0.80)
    -v, --verbose                   Print neural triage/discovery telemetry to stderr
    -h, --help                      Show this help message"
    );
}
