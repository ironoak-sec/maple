//! Maple v4 CLI (`maple scan` and `maple diff`).

#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process;
use std::sync::Arc;

use maple::{
    ContractArchive, ScanConfig, ScanReport, default_embedded_contracts, diff_repo, format_json,
    format_sarif, format_text, scan_path,
};

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        print_usage();
        return;
    }

    match args[0].as_str() {
        "scan" => run_scan(&args[1..]),
        "diff" => run_diff(&args[1..]),
        other => {
            eprintln!("error: unknown subcommand `{other}`");
            print_usage();
            process::exit(2);
        }
    }
}

fn run_scan(args: &[String]) {
    let mut target: Option<PathBuf> = None;
    let mut format = "text".to_string();
    let mut output_file: Option<PathBuf> = None;
    let mut cfg = ScanConfig::default();

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "-f" | "--format" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("error: --format requires `text`, `json`, or `sarif`");
                    process::exit(2);
                }
                format = args[i].clone();
            }
            "-o" | "--output" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("error: -o/--output requires a file path");
                    process::exit(2);
                }
                output_file = Some(PathBuf::from(&args[i]));
            }
            "--workers" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("error: --workers requires a number");
                    process::exit(2);
                }
                cfg.max_workers = args[i].parse().unwrap_or_else(|_| {
                    eprintln!("error: invalid --workers value `{}`", args[i]);
                    process::exit(2);
                });
            }
            "--strict-oom" => cfg.strict_oom = true,
            "--include-tests" => cfg.include_tests = true,
            "--exclude-dir" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("error: --exclude-dir requires a directory name or path");
                    process::exit(2);
                }
                for item in args[i].split(',') {
                    let s = item.trim();
                    if !s.is_empty() {
                        cfg.exclude_dirs.push(s.to_string());
                    }
                }
            }
            "--exclude" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("error: --exclude requires a path or pattern");
                    process::exit(2);
                }
                for item in args[i].split(',') {
                    let s = item.trim();
                    if !s.is_empty() {
                        cfg.exclude_paths.push(s.to_string());
                    }
                }
            }
            "-h" | "--help" => {
                print_usage();
                return;
            }
            flag if flag.starts_with('-') => {
                eprintln!("error: unknown flag `{flag}`");
                process::exit(2);
            }
            path_arg => {
                target = Some(PathBuf::from(path_arg));
            }
        }
        i += 1;
    }

    let Some(root) = target else {
        eprintln!("error: missing <path> argument");
        print_usage();
        process::exit(2);
    };

    cfg.contracts = load_env_contracts();

    match scan_path(&root, &cfg) {
        Ok(report) => emit_report(&report, &format, output_file.as_deref()),
        Err(err) => {
            eprintln!("error: {err}");
            process::exit(1);
        }
    }
}

fn run_diff(args: &[String]) {
    let mut target: Option<PathBuf> = None;
    let mut base_ref: Option<String> = None;
    let mut head_ref: Option<String> = None;
    let mut format = "text".to_string();
    let mut output_file: Option<PathBuf> = None;
    let mut cfg = ScanConfig::default();

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--base" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("error: --base requires a git ref");
                    process::exit(2);
                }
                base_ref = Some(args[i].clone());
            }
            "--head" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("error: --head requires a git ref");
                    process::exit(2);
                }
                head_ref = Some(args[i].clone());
            }
            "-f" | "--format" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("error: --format requires `text`, `json`, or `sarif`");
                    process::exit(2);
                }
                format = args[i].clone();
            }
            "-o" | "--output" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("error: -o/--output requires a file path");
                    process::exit(2);
                }
                output_file = Some(PathBuf::from(&args[i]));
            }
            "--workers" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("error: --workers requires a number");
                    process::exit(2);
                }
                cfg.max_workers = args[i].parse().unwrap_or_else(|_| {
                    eprintln!("error: invalid --workers value `{}`", args[i]);
                    process::exit(2);
                });
            }
            "--strict-oom" => cfg.strict_oom = true,
            "--include-tests" => cfg.include_tests = true,
            "--exclude-dir" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("error: --exclude-dir requires a directory name or path");
                    process::exit(2);
                }
                for item in args[i].split(',') {
                    let s = item.trim();
                    if !s.is_empty() {
                        cfg.exclude_dirs.push(s.to_string());
                    }
                }
            }
            "--exclude" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("error: --exclude requires a path or pattern");
                    process::exit(2);
                }
                for item in args[i].split(',') {
                    let s = item.trim();
                    if !s.is_empty() {
                        cfg.exclude_paths.push(s.to_string());
                    }
                }
            }
            "-h" | "--help" => {
                print_usage();
                return;
            }
            flag if flag.starts_with('-') => {
                eprintln!("error: unknown flag `{flag}`");
                process::exit(2);
            }
            path_arg => {
                target = Some(PathBuf::from(path_arg));
            }
        }
        i += 1;
    }

    let Some(root) = target else {
        eprintln!("error: missing <path> argument");
        print_usage();
        process::exit(2);
    };
    let Some(base) = base_ref else {
        eprintln!("error: missing required --base <ref> argument");
        print_usage();
        process::exit(2);
    };

    cfg.contracts = load_env_contracts();

    match diff_repo(&root, &base, head_ref.as_deref(), &cfg) {
        Ok(report) => emit_report(&report, &format, output_file.as_deref()),
        Err(err) => {
            eprintln!("error: {err}");
            process::exit(1);
        }
    }
}

fn load_env_contracts() -> Option<Arc<ContractArchive>> {
    let Some(raw) = env::var_os("MAPLE_CONTRACTS") else {
        return Some(default_embedded_contracts());
    };
    if raw.is_empty() {
        return None;
    }
    let mut combined: Option<ContractArchive> = None;
    for path in env::split_paths(&raw) {
        if path.as_os_str().is_empty() {
            continue;
        }
        let bytes = match fs::read(&path) {
            Ok(b) => b,
            Err(e) => {
                eprintln!(
                    "error: failed to read contract archive {}: {e}",
                    path.display()
                );
                process::exit(1);
            }
        };
        let archive = match ContractArchive::from_bytes(&bytes) {
            Ok(a) => a,
            Err(e) => {
                eprintln!("error: invalid contract archive {}: {e}", path.display());
                process::exit(1);
            }
        };
        match &mut combined {
            None => combined = Some(archive),
            Some(acc) => acc.merge(&archive),
        }
    }
    combined.map(Arc::new)
}

fn emit_report(report: &ScanReport, format: &str, output_file: Option<&std::path::Path>) {
    let rendered = match format {
        "json" => format_json(report),
        "sarif" => format_sarif(report),
        "text" => format_text(report),
        other => {
            eprintln!("error: unsupported --format `{other}` (use `text`, `json`, or `sarif`)");
            process::exit(2);
        }
    };
    if let Some(path) = output_file {
        if let Err(e) = fs::write(path, rendered) {
            eprintln!("error: failed to write {}: {e}", path.display());
            process::exit(1);
        }
    } else {
        print!("{rendered}");
    }
}

fn print_usage() {
    eprintln!(
        "Maple v4 — DE-WPDS + Delta-WPDS + Hardened CSMI SAST Engine\n\
         \n\
         USAGE:\n\
           maple scan <path> [OPTIONS]\n\
           maple diff <path> --base <ref> [--head <ref>] [OPTIONS]\n\
         \n\
         OPTIONS:\n\
           -f, --format <text|json|sarif>   Output format (default: text)\n\
           -o, --output <file>              Write report to file instead of stdout\n\
           --workers <N>                    Worker thread count (default: auto)\n\
           --strict-oom                     Report unchecked malloc NULL dereferences\n\
           --include-tests                  Include auto-detected test files & directories\n\
           --exclude-dir <dir>              Exclude directory name/path (repeatable, comma-separated)\n\
           --exclude <pattern>              Exclude path/glob pattern with `*` (repeatable, comma-separated)"
    );
}
