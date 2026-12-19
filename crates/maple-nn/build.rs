use std::{env, fs, io::ErrorKind, path::PathBuf, process::Command};

fn main() {
    let target = env::var("TARGET").unwrap();
    let is_apple = target.contains("apple-darwin");
    let is_linux = target.contains("linux");
    let is_windows = target.contains("windows");
    let is_msvc = target.contains("windows-msvc");

    println!("cargo:rerun-if-changed=asm/nn_aarch64.S");
    println!("cargo:rerun-if-changed=asm/nn_aarch64_sme.S");
    println!("cargo:rerun-if-changed=asm/nn_aarch64_sme2.S");
    println!("cargo:rerun-if-changed=asm/nn_x86_64.S");
    println!("cargo:rerun-if-env-changed=CC");
    println!("cargo:rerun-if-env-changed=AR");
    println!("cargo::rustc-check-cfg=cfg(maple_nn_has_sme)");
    println!("cargo::rustc-check-cfg=cfg(maple_nn_has_sme2)");

    let (arch, name) = if target.starts_with("aarch64-") && (is_apple || is_linux) {
        ("arm64", "nn_aarch64")
    } else if target.starts_with("x86_64-") && (is_apple || is_linux || is_windows) {
        ("x86_64", "nn_x86_64")
    } else {
        panic!(
            "maple-nn requires an AArch64 (macOS/Linux) or x86_64 (macOS/Linux/Windows) target; \
             there is no non-assembly fallback (got {target})"
        );
    };

    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let archive = out.join(if is_msvc {
        "maple_nn_asm.lib"
    } else {
        "libmaple_nn_asm.a"
    });

    let compiler = env::var("CC")
        .ok()
        .filter(|v| !v.is_empty())
        .unwrap_or_else(|| {
            if is_windows {
                find_tool(
                    &[
                        "clang.exe",
                        "clang",
                        "clang-cl.exe",
                        "clang-cl",
                        "gcc.exe",
                        "gcc",
                    ],
                    &[
                        r"C:\Program Files\LLVM\bin\clang.exe",
                        r"C:\Program Files\LLVM\bin\clang-cl.exe",
                    ],
                )
                .unwrap_or_else(|| "clang".into())
            } else {
                "clang".into()
            }
        });
    let compiler_name = PathBuf::from(&compiler)
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("")
        .to_ascii_lowercase();
    let compiler_is_clang_cl = compiler_name.starts_with("clang-cl");
    let compiler_is_clang = compiler_name.contains("clang");

    let source = format!("asm/{name}.S");
    let object = out.join(if is_msvc {
        format!("{name}.obj")
    } else {
        format!("{name}.o")
    });

    let mut cc = Command::new(&compiler);
    if compiler_is_clang_cl {
        cc.arg("/c")
            .arg(format!("--target={target}"))
            .arg(&source)
            .arg(format!("/Fo{}", object.display()));
    } else {
        cc.args(["-c", "-x", "assembler-with-cpp", &source, "-o"])
            .arg(&object);
        if is_apple && (compiler_is_clang || compiler_name == "cc") {
            cc.args(["-arch", arch]);
        } else if compiler_is_clang {
            cc.arg(format!("--target={target}"));
        }
    }

    let status = cc.status().unwrap_or_else(|err| {
        if err.kind() == ErrorKind::NotFound && is_windows {
            panic!(
                "failed to find `{compiler}` to assemble `{source}` for `{target}`. \
                 Windows builds require Clang (e.g. `winget install LLVM.LLVM` or the \
                 Visual Studio \"C++ Clang Compiler for Windows\" component), or set `CC` \
                 to a GAS-compatible assembler."
            );
        }
        panic!("failed to run `{compiler}` for `{source}` ({target}): {err}");
    });
    assert!(status.success(), "assembly failed for {source} ({target})");

    let mut objects = vec![object];
    if target.starts_with("aarch64-") && (is_apple || is_linux) && !compiler_is_clang_cl {
        for (march, stem, cfg_name) in [
            ("-march=armv9-a+sme", "nn_aarch64_sme", "maple_nn_has_sme"),
            (
                "-march=armv9-a+sme2",
                "nn_aarch64_sme2",
                "maple_nn_has_sme2",
            ),
        ] {
            let ext_source = format!("asm/{stem}.S");
            let ext_object = out.join(format!("{stem}.o"));
            let mut ext_cc = Command::new(&compiler);
            ext_cc
                .args(["-c", "-x", "assembler-with-cpp", march, &ext_source, "-o"])
                .arg(&ext_object);
            if is_apple && (compiler_is_clang || compiler_name == "cc") {
                ext_cc.args(["-arch", arch]);
            } else if compiler_is_clang {
                ext_cc.arg(format!("--target={target}"));
            }
            if ext_cc
                .stderr(std::process::Stdio::null())
                .status()
                .is_ok_and(|s| s.success())
            {
                objects.push(ext_object);
                println!("cargo:rustc-cfg={cfg_name}");
            }
        }
    }

    if archive.exists() {
        fs::remove_file(&archive).expect("replace the maple-nn runtime archive");
    }

    let archiver = env::var("AR")
        .ok()
        .filter(|v| !v.is_empty())
        .unwrap_or_else(|| {
            if is_msvc {
                find_tool(
                    &[
                        "llvm-lib.exe",
                        "llvm-lib",
                        "lib.exe",
                        "llvm-ar.exe",
                        "llvm-ar",
                        "ar.exe",
                        "ar",
                    ],
                    &[
                        r"C:\Program Files\LLVM\bin\llvm-lib.exe",
                        r"C:\Program Files\LLVM\bin\llvm-ar.exe",
                    ],
                )
                .unwrap_or_else(|| "ar".into())
            } else if is_windows {
                find_tool(
                    &["ar.exe", "ar", "llvm-ar.exe", "llvm-ar"],
                    &[r"C:\Program Files\LLVM\bin\llvm-ar.exe"],
                )
                .unwrap_or_else(|| "ar".into())
            } else {
                "ar".into()
            }
        });

    let archiver_is_lib = PathBuf::from(&archiver)
        .file_name()
        .and_then(|n| n.to_str())
        .is_some_and(|n| {
            let lower = n.to_ascii_lowercase();
            lower == "lib" || lower == "lib.exe" || lower.starts_with("llvm-lib")
        });

    let mut ar_cmd = Command::new(&archiver);
    if archiver_is_lib {
        ar_cmd
            .arg("/NOLOGO")
            .arg(format!("/OUT:{}", archive.display()));
        for obj in &objects {
            ar_cmd.arg(obj);
        }
    } else {
        ar_cmd.arg("crs").arg(&archive);
        for obj in &objects {
            ar_cmd.arg(obj);
        }
    }
    let ar_status = ar_cmd.status().unwrap_or_else(|err| {
        if err.kind() == ErrorKind::NotFound && is_windows {
            panic!(
                "failed to find archiver `{archiver}` for `{target}`. \
                 Install LLVM (`llvm-lib`) or MSVC Build Tools (`lib.exe`), or set `AR`."
            );
        }
        panic!("failed to run archiver `{archiver}` ({target}): {err}");
    });
    assert!(ar_status.success(), "archive failed");

    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static=maple_nn_asm");
}

fn find_tool(candidates: &[&str], extra_paths: &[&str]) -> Option<String> {
    if let Some(path) = env::var_os("PATH") {
        let dirs: Vec<PathBuf> = env::split_paths(&path).collect();
        for candidate in candidates {
            for dir in &dirs {
                if dir.join(candidate).is_file() {
                    return Some((*candidate).into());
                }
            }
        }
    }
    for extra in extra_paths {
        if PathBuf::from(extra).is_file() {
            return Some((*extra).into());
        }
    }
    None
}
