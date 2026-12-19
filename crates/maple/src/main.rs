#![forbid(unsafe_code)]

use std::env;
use std::path::PathBuf;
use std::process;

use maple::{GraphConfig, format_json, format_text, scan_path};

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        print_usage();
        return;
    }

    if args[0] != "scan" {
        eprintln!("error: unknown subcommand `{}`", args[0]);
        print_usage();
        process::exit(2);
    }

    let mut target: Option<PathBuf> = None;
    let mut format = "text".to_string();
    let mut cfg = GraphConfig::default();

    let mut i = 1usize;
    while i < args.len() {
        match args[i].as_str() {
            "--format" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("error: --format requires `text` or `json`");
                    process::exit(2);
                }
                format = args[i].clone();
            }
            "--include-cli" => cfg.include_cli_entries = true,
            "--include-tests" => cfg.include_tests = true,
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

    match scan_path(&root, &cfg) {
        Ok(report) => {
            let output = match format.as_str() {
                "json" => format_json(&report),
                "text" => format_text(&report),
                other => {
                    eprintln!("error: unsupported --format `{other}` (use `text` or `json`)");
                    process::exit(2);
                }
            };
            print!("{output}");
        }
        Err(err) => {
            eprintln!("error: {err}");
            process::exit(1);
        }
    }
}

fn print_usage() {
    eprintln!(
        "Maple v3 — Constructive Witness (E, pi, x) SAST Engine\n\
         \n\
         USAGE:\n\
           maple scan <path> [OPTIONS]\n\
         \n\
         OPTIONS:\n\
           --format <text|json>   Output format (default: text)\n\
           --include-cli          Include local CLI commands (e.g. BaseCommand.handle)\n\
           --include-tests        Include test functions\n\
           --workers <N>          Worker thread count (default: auto)"
    );
}
