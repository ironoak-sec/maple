//! Offline Algebraic Morphism Contract Compiler & Inspector CLI (`MAPC1`).
//!
//! Usage:
//!   cargo run --profile ci --example compile_contracts -- <src-dir>... -o <out.mapc> [--strip] [--stats]
//!   cargo run --profile ci --example compile_contracts -- --dump <file.mapc> [--lang <lang>]

#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process;
use std::time::Instant;

use maple::{ContractArchive, contract_lang_id};
use maple_dewpds::contracts::compile_directories;

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        print_usage();
        return;
    }

    let mut dump_path: Option<PathBuf> = None;
    let mut lang_filter: Option<String> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut dirs: Vec<PathBuf> = Vec::new();
    let mut strip_symtab = false;
    let mut print_stats = false;
    let mut workers: usize = 0;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--dump" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("error: --dump requires a .mapc file path");
                    process::exit(2);
                }
                dump_path = Some(PathBuf::from(&args[i]));
            }
            "--lang" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("error: --lang requires a language key");
                    process::exit(2);
                }
                lang_filter = Some(args[i].clone());
            }
            "-o" | "--output" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("error: -o/--output requires a .mapc output path");
                    process::exit(2);
                }
                out_path = Some(PathBuf::from(&args[i]));
            }
            "--workers" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("error: --workers requires a number");
                    process::exit(2);
                }
                workers = args[i].parse().unwrap_or_else(|_| {
                    eprintln!("error: invalid --workers `{}`", args[i]);
                    process::exit(2);
                });
            }
            "--strip" => strip_symtab = true,
            "--stats" => print_stats = true,
            "-h" | "--help" => {
                print_usage();
                return;
            }
            flag if flag.starts_with('-') => {
                eprintln!("error: unknown flag `{flag}`");
                process::exit(2);
            }
            dir_arg => dirs.push(PathBuf::from(dir_arg)),
        }
        i += 1;
    }

    if let Some(path) = dump_path {
        let bytes = fs::read(&path).unwrap_or_else(|e| {
            eprintln!("error: failed to read {}: {e}", path.display());
            process::exit(1);
        });
        let archive = ContractArchive::from_bytes(&bytes).unwrap_or_else(|e| {
            eprintln!("error: invalid archive {}: {e}", path.display());
            process::exit(1);
        });
        let lf = lang_filter.as_deref().and_then(contract_lang_id);
        if print_stats {
            print!("{}", archive.format_stats());
        } else {
            print!("{}", archive.format_dump(lf));
        }
        return;
    }

    if dirs.is_empty() {
        eprintln!("error: provide at least one <src-dir> to compile (or --dump <file.mapc>)");
        print_usage();
        process::exit(2);
    }

    let t0 = Instant::now();
    let archive = compile_directories(&dirs, workers).unwrap_or_else(|e| {
        eprintln!("error: contract compilation failed: {e}");
        process::exit(1);
    });
    let elapsed_ms = t0.elapsed().as_millis();

    let bytes = archive.to_bytes(!strip_symtab);
    if let Some(out) = out_path {
        if let Err(e) = fs::write(&out, &bytes) {
            eprintln!("error: failed to write {}: {e}", out.display());
            process::exit(1);
        }
        eprintln!(
            "compiled {} records ({} bytes, symtab={}) in {} ms -> {}",
            archive.records.len(),
            bytes.len(),
            !strip_symtab,
            elapsed_ms,
            out.display()
        );
    }
    if print_stats {
        print!("{}", archive.format_stats());
    }
}

fn print_usage() {
    eprintln!(
        "Maple MAPC1 Offline Algebraic Morphism Contract Compiler\n\
         \n\
         USAGE:\n\
           compile_contracts <src-dir>... -o <out.mapc> [--strip] [--stats] [--workers N]\n\
           compile_contracts --dump <file.mapc> [--lang <lang>] [--stats]"
    );
}
