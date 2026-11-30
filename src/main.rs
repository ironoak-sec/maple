//! Maple CLI — zero-dependency polyglot SAST scanner.

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

use maple::{RulePack, ScanConfig, Scanner, Severity, VERSION, builtin_rules, sarif};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OutputFormat {
    Text,
    Json,
    Sarif,
}

fn main() -> ExitCode {
    match run() {
        Ok(code) => code,
        Err(msg) => {
            eprintln!("maple: {msg}");
            ExitCode::from(2)
        }
    }
}

fn run() -> Result<ExitCode, String> {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        print_usage();
        return Ok(ExitCode::SUCCESS);
    }

    match args[0].as_str() {
        "version" | "-V" | "--version" => {
            println!("maple {VERSION} (powered by Ironoak)");
            Ok(ExitCode::SUCCESS)
        }
        "rules" => {
            print_rules();
            Ok(ExitCode::SUCCESS)
        }
        "scan" => cmd_scan(&args[1..]),
        other => Err(format!(
            "unknown subcommand `{other}`. Run `maple --help` for usage."
        )),
    }
}

fn cmd_scan(args: &[String]) -> Result<ExitCode, String> {
    let mut target: Option<PathBuf> = None;
    let mut format = OutputFormat::Text;
    let mut output_path: Option<PathBuf> = None;
    let mut fail_on: Option<Severity> = None;
    let mut config = ScanConfig::default();
    let mut custom_packs: Vec<RulePack> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                print_scan_usage();
                return Ok(ExitCode::SUCCESS);
            }
            "-f" | "--format" => {
                let val = next_arg(args, &mut i, "--format")?;
                format = match val.to_ascii_lowercase().as_str() {
                    "text" => OutputFormat::Text,
                    "json" => OutputFormat::Json,
                    "sarif" => OutputFormat::Sarif,
                    _ => {
                        return Err(format!(
                            "unsupported format `{val}` (expected text|json|sarif)"
                        ));
                    }
                };
            }
            "-o" | "--output" => {
                output_path = Some(PathBuf::from(next_arg(args, &mut i, "--output")?));
            }
            "--lang" | "--languages" => {
                let val = next_arg(args, &mut i, "--lang")?;
                let langs: Vec<String> = val
                    .split(',')
                    .map(|s| s.trim().to_ascii_lowercase())
                    .filter(|s| !s.is_empty())
                    .collect();
                config.languages = Some(langs);
            }
            "--pack" | "--packs" => {
                let val = next_arg(args, &mut i, "--pack")?;
                for item in val.split(',') {
                    let pack = RulePack::parse(item).ok_or_else(|| {
                        format!("unknown rule pack `{item}` (expected sast|aws-cdk|dockerfile)")
                    })?;
                    if !custom_packs.contains(&pack) {
                        custom_packs.push(pack);
                    }
                }
            }
            "--rules" => {
                let val = next_arg(args, &mut i, "--rules")?;
                config.ioq_rule_paths.push(PathBuf::from(val));
            }
            "--min-severity" | "--severity" => {
                let val = next_arg(args, &mut i, "--min-severity")?;
                config.min_severity = Severity::parse(&val).ok_or_else(|| {
                    format!("invalid severity `{val}` (expected info|low|medium|high|critical)")
                })?;
            }
            "--fail-on" => {
                let val = next_arg(args, &mut i, "--fail-on")?;
                fail_on = Some(
                    Severity::parse(&val)
                        .ok_or_else(|| format!("invalid --fail-on severity `{val}`"))?,
                );
            }
            flag if flag.starts_with('-') => {
                return Err(format!("unknown option `{flag}`"));
            }
            positional => {
                if target.is_some() {
                    return Err(format!("unexpected extra target path `{positional}`"));
                }
                target = Some(PathBuf::from(positional));
            }
        }
        i += 1;
    }

    if !custom_packs.is_empty() {
        config.rule_packs = custom_packs;
    }

    let target = target.unwrap_or_else(|| PathBuf::from("."));
    let scanner = Scanner::new(config);
    let report = scanner.scan_path(&target)?;

    let rendered = match format {
        OutputFormat::Text => sarif::to_text(&report),
        OutputFormat::Json => sarif::to_json(&report),
        OutputFormat::Sarif => sarif::to_sarif(&report),
    };

    if let Some(out) = output_path {
        if let Some(parent) = out.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create directory {}: {e}", parent.display()))?;
        }
        fs::write(&out, rendered).map_err(|e| format!("failed to write {}: {e}", out.display()))?;
    } else {
        print!("{rendered}");
    }

    if let Some(threshold) = fail_on
        && report.findings.iter().any(|f| f.severity >= threshold)
    {
        return Ok(ExitCode::from(1));
    }

    Ok(ExitCode::SUCCESS)
}

fn next_arg(args: &[String], i: &mut usize, flag: &str) -> Result<String, String> {
    *i += 1;
    args.get(*i)
        .cloned()
        .ok_or_else(|| format!("missing value for `{flag}`"))
}

fn print_rules() {
    let rules = builtin_rules();
    println!(
        "{:<18} {:<10} {:<12} {:<18} DESCRIPTION",
        "RULE ID", "SEVERITY", "PACK", "CWE"
    );
    println!("{}", "-".repeat(96));
    for r in &rules {
        println!(
            "{:<18} {:<10} {:<12} {:<18} {}",
            r.id,
            r.severity.as_str(),
            r.pack.as_str(),
            r.cwes.join(","),
            r.short_description
        );
    }
    println!("\nTotal built-in rules: {}", rules.len());
}

fn print_usage() {
    println!(
        "maple {VERSION} — Zero-dependency polyglot SAST engine powered by Ironoak\n\n\
         USAGE:\n  \
           maple <SUBCOMMAND> [OPTIONS]\n\n\
         SUBCOMMANDS:\n  \
           scan <PATH>    Scan a file or directory for security findings\n  \
           rules          List all built-in Maple security rules and CWE mappings\n  \
           version        Print version information\n\n\
         Run `maple scan --help` for scan options."
    );
}

fn print_scan_usage() {
    println!(
        "USAGE:\n  \
           maple scan [PATH] [OPTIONS]\n\n\
         OPTIONS:\n  \
           -f, --format <text|json|sarif>   Output format (default: text)\n  \
           -o, --output <FILE>              Write output to file instead of stdout\n  \
               --lang <L1,L2,...>           Restrict scan to specific Ironoak languages\n  \
               --pack <P1,P2,...>           Enable specific packs (sast, aws-cdk, dockerfile)\n  \
               --rules <FILE.ioq>           Load additional Ironoak .ioq DSL rules (repeatable)\n  \
               --min-severity <LEVEL>       Minimum severity (info|low|medium|high|critical)\n  \
               --fail-on <LEVEL>            Exit with status 1 if any finding meets severity\n"
    );
}
