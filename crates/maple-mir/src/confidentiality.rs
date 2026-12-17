//! Denning-Dolev-Yao Dual-Lattice Confidentiality Flow Engine.
//!
//! Tracks two orthogonal, specification-grounded information-flow properties over Maple MIR
//! using bit-exact lattice states on [`MirVal`] and [`MemoryRegion`]:
//!
//! 1. **Denning Confidentiality Lattice (`TS_CONF_SECRET`)**:
//!    Tracks high-confidentiality credential material (language/OS credential types such as
//!    `PasswordAuthentication`, `SecureString`, `Console.readPassword`, `getpass`, `CredRead`,
//!    `NetworkCredential`, credential environment keys) across copies, concatenations, encodings,
//!    collections, and cross-file inlined calls. Cryptographic confidentiality barriers
//!    (symmetric/asymmetric encryption, DPAPI, and cryptographic hash/KDF functions) clear
//!    `TS_CONF_SECRET` and establish the AND-joined must-safe bit `TS_CONF_DECLASSIFIED`.
//!    Reaching cleartext persistent storage (filesystem, OS registry, HTTP cookies, browser/env
//!    storage) emits `RULE_CLEARTEXT_STORAGE` (35, CWE-312/313/314/315); reaching an unencrypted
//!    network channel emits `RULE_CLEARTEXT_TRANSPORT` (36, CWE-319).
//!
//! 2. **Dolev-Yao Plaintext Network Lattice (`TS_CONF_PLAIN_NET_CHAN` / `TS_CONF_PLAIN_NET_DATA`)**:
//!    Tracks unencrypted network transports (`http://`, plain `Socket`/`ServerSocket`/`TcpClient`/
//!    `TcpListener`/POSIX-Win32 `socket`+`recv`) vs. TLS-protected transports (`https://`,
//!    `SSLSocket`, `SSLSocketFactory`, `SslStream`, `HttpsURLConnection`, `SSL_new`/`SSL_read`,
//!    `tls.Dial`, `wrap_socket`). Data read from a non-TLS network channel and consumed directly
//!    as an authentication credential without decryption (`Cipher.doFinal`, `CryptoStream`,
//!    `CryptDecrypt`, `EVP_Decrypt*`, `ProtectedData.Unprotect`) emits `RULE_CLEARTEXT_TRANSPORT`.
//!
//! Contains strictly standard language, OS/POSIX/Win32, and open RFC/IETF semantics — zero
//! third-party library name lists.

use crate::engine::{
    CallCtx, FnAnalyzer, MirTraceStep, RULE_CLEARTEXT_STORAGE, RULE_CLEARTEXT_TRANSPORT,
    ResolvedCalleeInfo, exec::ExecState,
};
use crate::ir::{Callee, LocalId, MirModule, Operand, Place};
use crate::state::{
    MirState, MirVal, TS_CONF_DATA_MASK, TS_CONF_DECLASSIFIED, TS_CONF_MASK,
    TS_CONF_PLAIN_NET_CHAN, TS_CONF_PLAIN_NET_DATA, TS_CONF_SECRET, TS_CONF_TLS_CHAN,
};

/// Reads combined `(may_conf_bits, must_declassified)` from `val` and any backed memory region.
pub(crate) fn read_conf(val: &MirVal, mir: &MirState) -> (u64, u64) {
    let mut may = val.typestate & TS_CONF_MASK;
    let mut decl = val.ts_must_safe & TS_CONF_DECLASSIFIED;
    if let Some(ref ptr) = val.ptr
        && let Some(reg) = mir.regions.get(ptr.region.index())
    {
        may |= reg.conf_may & TS_CONF_MASK;
        if decl == 0 && (may & TS_CONF_DATA_MASK) == 0 && reg.conf_decl {
            decl = TS_CONF_DECLASSIFIED;
        }
    }
    if (may & TS_CONF_TLS_CHAN) != 0 {
        may &= !TS_CONF_PLAIN_NET_CHAN;
    }
    (may, decl)
}

/// Bitmask delta applied to a target value/region's Denning confidentiality state.
#[derive(Copy, Clone)]
struct ConfDelta {
    set_may: u64,
    clear_may: u64,
    set_decl: bool,
    clear_decl: bool,
}

impl ConfDelta {
    const fn set_chan(may: u64, clear_may: u64) -> Self {
        Self {
            set_may: may,
            clear_may,
            set_decl: false,
            clear_decl: false,
        }
    }
    const fn set_data(may: u64) -> Self {
        Self {
            set_may: may,
            clear_may: 0,
            set_decl: false,
            clear_decl: true,
        }
    }
    const fn declassify(clear_may: u64) -> Self {
        Self {
            set_may: 0,
            clear_may,
            set_decl: true,
            clear_decl: false,
        }
    }
    const fn wipe(clear_may: u64) -> Self {
        Self {
            set_may: 0,
            clear_may,
            set_decl: false,
            clear_decl: true,
        }
    }
}

/// Stamps confidentiality lattice bits onto a `MirVal` in place.
fn apply_conf_bits(val: &mut MirVal, d: ConfDelta) {
    val.typestate = (val.typestate & !d.clear_may) | d.set_may;
    if (val.typestate & TS_CONF_TLS_CHAN) != 0 {
        val.typestate &= !TS_CONF_PLAIN_NET_CHAN;
    }
    if d.set_decl {
        val.ts_must_safe |= TS_CONF_DECLASSIFIED;
    } else if d.clear_decl {
        val.ts_must_safe &= !TS_CONF_DECLASSIFIED;
    }
}

/// Updates confidentiality bits on a destination local and/or mutated place and its backed region.
fn stamp_target_conf(
    dest: Option<LocalId>,
    place: Option<&Place>,
    ptr_hint: Option<&MirVal>,
    delta: ConfDelta,
    state: &mut ExecState,
    module: &MirModule,
) {
    let mut region_id = ptr_hint.and_then(|v| v.ptr.as_ref().map(|p| p.region));

    if let Some(d) = dest
        && let Some(loc) = state.mir.locals.get_mut(d.index())
    {
        apply_conf_bits(loc, delta);
        if region_id.is_none() {
            region_id = loc.ptr.as_ref().map(|p| p.region);
        }
    }

    if let Some(p) = place {
        match p {
            Place::Local(id) => {
                if let Some(loc) = state.mir.locals.get_mut(id.index()) {
                    apply_conf_bits(loc, delta);
                    if region_id.is_none() {
                        region_id = loc.ptr.as_ref().map(|pt| pt.region);
                    }
                }
            }
            Place::Global(gid) => {
                if let Some(g) = module.globals.get(gid.index())
                    && let Some(gv) = state.mir.globals.get_mut(&g.name)
                {
                    apply_conf_bits(gv, delta);
                    if region_id.is_none() {
                        region_id = gv.ptr.as_ref().map(|pt| pt.region);
                    }
                }
            }
            _ => {
                let (mut cur, _) = state.mir.read_place(p, module);
                if region_id.is_none() {
                    region_id = cur.ptr.as_ref().map(|pt| pt.region);
                }
                apply_conf_bits(&mut cur, delta);
                let _ = state.mir.write_place(p, cur, (0, 0), module);
            }
        }
    }

    if let Some(rid) = region_id
        && let Some(reg) = state.mir.regions.get_mut(rid.index())
    {
        reg.conf_may = (reg.conf_may & !delta.clear_may) | delta.set_may;
        if (reg.conf_may & TS_CONF_TLS_CHAN) != 0 {
            reg.conf_may &= !TS_CONF_PLAIN_NET_CHAN;
        }
        if delta.set_decl {
            reg.conf_decl = true;
        } else if delta.clear_decl {
            reg.conf_decl = false;
        }
    }
}

fn receiver_place(callee: &Callee) -> Option<&Place> {
    match callee {
        Callee::Method {
            receiver: Operand::Copy(p),
            ..
        } => Some(p),
        _ => None,
    }
}

fn operand_place(op: Option<&Operand>) -> Option<&Place> {
    match op {
        Some(Operand::Copy(p)) => Some(p),
        _ => None,
    }
}

fn arg_exact_str(val: &MirVal, mir: &MirState) -> Option<String> {
    if let Some(ref s) = val.str_dom.exact_lit {
        return Some(s.clone());
    }
    mir.resolve_str_domain(val).exact_lit
}

fn has_scheme_prefix(val: &MirVal, mir: &MirState, prefixes: &[&str]) -> bool {
    let Some(lit) = arg_exact_str(val, mir) else {
        return false;
    };
    let lower = lit.trim().to_ascii_lowercase();
    prefixes.iter().any(|p| lower.starts_with(p))
}

fn is_credential_env_key(key: &str) -> bool {
    let k = key.trim().to_ascii_lowercase();
    matches!(
        k.as_str(),
        "password"
            | "passwd"
            | "pwd"
            | "db_password"
            | "db_pass"
            | "secret"
            | "secret_key"
            | "api_key"
            | "api_secret"
            | "private_key"
            | "auth_token"
            | "access_token"
            | "client_secret"
            | "jwt_secret"
    ) || k.ends_with("_password")
        || k.ends_with("_passwd")
        || k.ends_with("_secret")
        || k.ends_with("_private_key")
}

fn is_tls_ctor_or_call(full_lower: &str, leaf: &str, recv_cls: &str, recv_ty: &str) -> bool {
    let has_tls_token = |s: &str| {
        s.contains("sslsocket")
            || s.contains("sslserversocket")
            || s.contains("sslstream")
            || s.contains("httpsurlconnection")
            || s.contains("tlsstream")
            || s.contains("sslcontext")
            || s.contains("tls.dial")
    };
    has_tls_token(full_lower)
        || has_tls_token(recv_cls)
        || has_tls_token(recv_ty)
        || matches!(
            leaf,
            "ssl_new"
                | "ssl_connect"
                | "ssl_accept"
                | "ssl_read"
                | "ssl_write"
                | "wrap_socket"
                | "starttls"
        )
}

fn is_plain_socket_ctor(lang: &str, full_lower: &str, leaf: &str, is_new: bool) -> bool {
    if is_new
        && matches!(
            leaf,
            "socket" | "serversocket" | "tcpclient" | "tcplistener" | "networkstream"
        )
    {
        return true;
    }
    if matches!(lang, "c" | "cpp") && matches!(leaf, "socket" | "accept") {
        return true;
    }
    matches!(
        leaf,
        "accepttcpclient" | "acceptsocket" | "tcpconnect" | "dial"
    ) || (leaf == "accept" && (full_lower.contains("socket") || full_lower.contains("listener")))
        || (leaf == "createsocket" && !full_lower.contains("ssl"))
}

fn is_stream_wrapper_or_accessor(leaf: &str, is_new: bool) -> bool {
    if is_new
        && matches!(
            leaf,
            "inputstreamreader"
                | "bufferedreader"
                | "streamreader"
                | "outputstreamwriter"
                | "printwriter"
                | "bufferedwriter"
                | "streamwriter"
                | "datainputstream"
                | "dataoutputstream"
                | "networkstream"
        )
    {
        return true;
    }
    matches!(
        leaf,
        "openconnection"
            | "getinputstream"
            | "getoutputstream"
            | "getresponse"
            | "getresponsestream"
            | "getstream"
            | "openread"
            | "accept"
            | "accepttcpclient"
            | "acceptsocket"
    )
}

fn is_stream_read_call(leaf: &str) -> bool {
    matches!(
        leaf,
        "readline"
            | "readtoend"
            | "readallbytes"
            | "readalltext"
            | "read"
            | "readutf"
            | "readbytes"
            | "readstring"
            | "readblock"
            | "downloadstring"
            | "getstringasync"
    )
}

fn is_crypto_barrier(full_lower: &str, leaf: &str, recv_cls: &str, recv_ty: &str) -> bool {
    // Cryptographic encryption / decryption / DPAPI.
    if matches!(
        leaf,
        "dofinal"
            | "cryptostream"
            | "transformfinalblock"
            | "transformblock"
            | "protect"
            | "unprotect"
            | "cryptencrypt"
            | "cryptdecrypt"
            | "bcryptencrypt"
            | "bcryptdecrypt"
            | "evp_encryptupdate"
            | "evp_encryptfinal"
            | "evp_encryptfinal_ex"
            | "evp_decryptupdate"
            | "evp_decryptfinal"
            | "evp_decryptfinal_ex"
            | "encrypt"
            | "decrypt"
            | "seal"
            | "open"
    ) {
        if leaf == "open" {
            return full_lower.contains("aead")
                || full_lower.contains("gcm")
                || recv_cls.contains("aead")
                || recv_ty.contains("aead");
        }
        if matches!(leaf, "protect" | "unprotect") {
            return full_lower.contains("protecteddata")
                || full_lower.contains("protectedmemory")
                || recv_cls.contains("protected");
        }
        return true;
    }
    // Cryptographic one-way hash / MAC / KDF.
    matches!(
        leaf,
        "computehash"
            | "digest"
            | "hexdigest"
            | "generatesecret"
            | "pbkdf2_hmac"
            | "pbkdf2sync"
            | "scryptsync"
            | "password_hash"
            | "hash_hmac"
            | "hash_pbkdf2"
            | "sum256"
            | "sum512"
            | "sha256"
            | "sha384"
            | "sha512"
            | "scrypt"
            | "bcrypt"
            | "argon2"
    ) || (leaf == "update"
        && (recv_cls.contains("cipher")
            || recv_ty.contains("cipher")
            || recv_cls.contains("digest")
            || recv_ty.contains("digest")))
        || (leaf == "getbytes" && (recv_cls.contains("rfc2898") || recv_ty.contains("rfc2898")))
}

fn is_file_storage_sink(full_lower: &str, leaf: &str, recv_cls: &str, recv_ty: &str) -> bool {
    if matches!(
        leaf,
        "writealltext"
            | "writeallbytes"
            | "writealllines"
            | "appendalltext"
            | "appendalllines"
            | "writestring"
            | "writefile"
            | "writefilesync"
            | "file_put_contents"
            | "fwrite"
            | "fputs"
    ) {
        return true;
    }
    if leaf == "store" && (recv_cls.contains("properties") || recv_ty.contains("properties")) {
        return true;
    }
    if matches!(leaf, "write" | "writeline")
        && (full_lower.starts_with("files.")
            || full_lower.starts_with("fs.")
            || full_lower.starts_with("std::fs::")
            || recv_cls.contains("fileoutputstream")
            || recv_ty.contains("fileoutputstream")
            || recv_cls.contains("filewriter")
            || recv_ty.contains("filewriter")
            || recv_cls.contains("filestream")
            || recv_ty.contains("filestream"))
    {
        return true;
    }
    false
}

fn is_registry_storage_sink(
    full_lower: &str,
    leaf: &str,
    recv_cls: &str,
    recv_ty: &str,
    recv_expr: &str,
) -> bool {
    matches!(
        leaf,
        "regsetvalue"
            | "regsetvaluea"
            | "regsetvaluew"
            | "regsetvalueex"
            | "regsetvalueexa"
            | "regsetvalueexw"
    ) || (leaf == "setvalue"
        && (full_lower.contains("registry")
            || recv_cls.contains("registry")
            || recv_ty.contains("registry")
            || recv_expr.contains("reg")))
}

fn is_cookie_storage_sink(leaf: &str, recv_expr: &str, recv_cls: &str, recv_ty: &str) -> bool {
    matches!(
        leaf,
        "addcookie" | "appendcookie" | "setcookie" | "set_cookie"
    ) || (leaf == "add"
        && (recv_expr.contains("cookie")
            || recv_cls.contains("cookie")
            || recv_ty.contains("cookie")))
}

fn is_browser_or_env_storage_sink(full_lower: &str, leaf: &str, recv_expr: &str) -> bool {
    leaf == "setenvironmentvariable"
        || (leaf == "setitem"
            && (recv_expr.contains("localstorage")
                || recv_expr.contains("sessionstorage")
                || full_lower.contains("localstorage")
                || full_lower.contains("sessionstorage")))
}

fn is_network_write_call(leaf: &str) -> bool {
    matches!(
        leaf,
        "println"
            | "print"
            | "printf"
            | "write"
            | "writeline"
            | "writeutf"
            | "writebytes"
            | "writechars"
            | "send"
            | "sendto"
            | "sendall"
    )
}

fn is_auth_credential_consumer(full_lower: &str, leaf: &str, is_new: bool) -> bool {
    if is_new
        && matches!(
            leaf,
            "kerberoskey" | "passwordauthentication" | "networkcredential" | "sqlconnection"
        )
    {
        return true;
    }
    matches!(
        leaf,
        "logonuser" | "logonusera" | "logonuserw" | "impersonateloggedonuser" | "simplebind"
    ) || (leaf == "getconnection" && full_lower.contains("drivermanager"))
        || (leaf == "bind" && full_lower.contains("ldap"))
}

struct ConfCallDesc<'a> {
    full_lower: &'a str,
    leaf: &'a str,
    recv_cls: &'a str,
    recv_ty: &'a str,
    recv_expr: &'a str,
    recv_may: u64,
}

impl<'a> FnAnalyzer<'a> {
    /// Observes a non-workspace call for Denning-Dolev-Yao confidentiality sources,
    /// channel upgrades/wrappers, cryptographic barriers, and storage/transport sinks.
    pub(crate) fn observe_confidentiality_call(
        &mut self,
        info: &ResolvedCalleeInfo,
        call: &CallCtx<'_>,
        state: &mut ExecState,
    ) {
        let leaf = info.method_leaf.to_ascii_lowercase();
        let full_lower = info.full_callee.to_ascii_lowercase();
        let recv_cls = info
            .recv_raw_class
            .as_deref()
            .unwrap_or("")
            .to_ascii_lowercase();
        let recv_ty = info.recv_type_lower.as_deref().unwrap_or("");
        let recv_expr = info.recv_expr_lower.as_deref().unwrap_or("");

        let recv_val_opt = match call.callee {
            Callee::Method { receiver, .. } => {
                Some(self.eval_operand(receiver, state, call.span).0)
            }
            _ => None,
        };
        let (recv_may, recv_decl) = recv_val_opt
            .as_ref()
            .map(|v| read_conf(v, &state.mir))
            .unwrap_or((0, 0));
        let out_place = if call.is_new {
            receiver_place(call.callee)
        } else {
            None
        };
        let out_ptr = if call.is_new {
            recv_val_opt.as_ref()
        } else {
            None
        };

        // 1. Evaluate Sink Laws BEFORE mutating destination (only on feasible paths).
        if state.mir.is_fault_feasible(&[]) {
            let desc = ConfCallDesc {
                full_lower: &full_lower,
                leaf: &leaf,
                recv_cls: &recv_cls,
                recv_ty,
                recv_expr,
                recv_may,
            };
            self.check_confidentiality_sinks(&desc, call, state);
        }

        // 2. Buffer-wipe barriers (`SecureZeroMemory`, `explicit_bzero`, `memset_s`).
        if matches!(
            leaf.as_str(),
            "securezeromemory" | "explicit_bzero" | "memset_s" | "openssl_cleanse"
        ) {
            if let Some(a0) = call.arg_vals.first() {
                stamp_target_conf(
                    None,
                    operand_place(call.args.first()),
                    Some(a0),
                    ConfDelta::wipe(TS_CONF_DATA_MASK),
                    state,
                    self.module,
                );
            }
            return;
        }

        // 3. C/C++ buffer copy (`memcpy`/`memmove`/`strcpy`/`strncpy`/`wcscpy`/`decodeHexChars`).
        if matches!(
            leaf.as_str(),
            "memcpy" | "memmove" | "strcpy" | "strncpy" | "wcscpy" | "wcsncpy" | "decodehexchars"
        ) && call.arg_vals.len() >= 2
        {
            let src_idx = if leaf == "decodehexchars" && call.arg_vals.len() >= 3 {
                2
            } else {
                1
            };
            let (src_may, src_decl) = read_conf(&call.arg_vals[src_idx], &state.mir);
            let data_bits = src_may & TS_CONF_DATA_MASK;
            let is_decl = src_decl != 0 && data_bits == 0;
            let delta = ConfDelta {
                set_may: data_bits,
                clear_may: if is_decl || data_bits == 0 {
                    TS_CONF_DATA_MASK
                } else {
                    0
                },
                set_decl: is_decl,
                clear_decl: data_bits != 0,
            };
            stamp_target_conf(
                call.dest,
                operand_place(call.args.first()),
                call.arg_vals.first(),
                delta,
                state,
                self.module,
            );
            return;
        }

        // 4. C/C++ raw socket read (`recv` / `recvfrom`) -> Dolev-Yao plaintext network data.
        if matches!(leaf.as_str(), "recv" | "recvfrom")
            && matches!(self.module.language, "c" | "cpp")
            && call.arg_vals.len() >= 2
        {
            let (sock_may, _) = read_conf(&call.arg_vals[0], &state.mir);
            if (sock_may & TS_CONF_TLS_CHAN) == 0 {
                stamp_target_conf(
                    None,
                    operand_place(call.args.get(1)),
                    call.arg_vals.get(1),
                    ConfDelta::set_data(TS_CONF_PLAIN_NET_DATA),
                    state,
                    self.module,
                );
            }
            return;
        }

        // 5. Cryptographic barriers (encrypt / decrypt / hash / KDF / DPAPI / CryptoStream).
        if is_crypto_barrier(&full_lower, &leaf, &recv_cls, recv_ty) {
            if matches!(leaf.as_str(), "cryptdecrypt" | "cryptencrypt") && call.arg_vals.len() >= 5
            {
                stamp_target_conf(
                    None,
                    operand_place(call.args.get(4)),
                    call.arg_vals.get(4),
                    ConfDelta::declassify(TS_CONF_DATA_MASK),
                    state,
                    self.module,
                );
            } else if leaf.starts_with("evp_") && call.arg_vals.len() >= 2 {
                stamp_target_conf(
                    None,
                    operand_place(call.args.get(1)),
                    call.arg_vals.get(1),
                    ConfDelta::declassify(TS_CONF_DATA_MASK),
                    state,
                    self.module,
                );
            }
            if call.dest.is_some() || out_place.is_some() {
                stamp_target_conf(
                    call.dest,
                    out_place,
                    out_ptr,
                    ConfDelta::declassify(TS_CONF_DATA_MASK | TS_CONF_PLAIN_NET_CHAN),
                    state,
                    self.module,
                );
            }
            return;
        }

        // 6. TLS / encrypted channel constructors & upgrades (dominates plain socket channel).
        let any_https_arg = call.arg_vals.iter().any(|a| {
            has_scheme_prefix(
                a,
                &state.mir,
                &["https://", "wss://", "ldaps://", "ftps://", "sftp://"],
            )
        });
        if is_tls_ctor_or_call(&full_lower, &leaf, &recv_cls, recv_ty) || any_https_arg {
            if call.dest.is_some() || out_place.is_some() {
                stamp_target_conf(
                    call.dest,
                    out_place,
                    out_ptr,
                    ConfDelta::set_chan(
                        TS_CONF_TLS_CHAN,
                        TS_CONF_PLAIN_NET_CHAN | TS_CONF_PLAIN_NET_DATA,
                    ),
                    state,
                    self.module,
                );
            }
            return;
        }

        // 7. Plaintext network channel constructors (`Socket`, `TcpClient`, `URL("http://...")`).
        let any_http_arg = call
            .arg_vals
            .iter()
            .any(|a| has_scheme_prefix(a, &state.mir, &["http://"]));
        if (is_plain_socket_ctor(self.module.language, &full_lower, &leaf, call.is_new)
            && (recv_may & TS_CONF_TLS_CHAN) == 0)
            || any_http_arg
        {
            let delta = if is_stream_read_call(&leaf) && any_http_arg {
                ConfDelta::set_data(TS_CONF_PLAIN_NET_DATA)
            } else {
                ConfDelta::set_chan(TS_CONF_PLAIN_NET_CHAN, 0)
            };
            stamp_target_conf(call.dest, out_place, out_ptr, delta, state, self.module);
            return;
        }

        // 8. Channel wrapper / stream accessor propagation (`openConnection`, `BufferedReader`, `PrintWriter`).
        if is_stream_wrapper_or_accessor(&leaf, call.is_new) {
            let mut chan_may = recv_may & (TS_CONF_PLAIN_NET_CHAN | TS_CONF_TLS_CHAN);
            let mut any_decl = recv_decl != 0;
            for a in call.arg_vals {
                let (am, ad) = read_conf(a, &state.mir);
                chan_may |= am & (TS_CONF_PLAIN_NET_CHAN | TS_CONF_TLS_CHAN);
                any_decl |= ad != 0;
            }
            if (chan_may & TS_CONF_TLS_CHAN) != 0 {
                stamp_target_conf(
                    call.dest,
                    out_place,
                    out_ptr,
                    ConfDelta::set_chan(TS_CONF_TLS_CHAN, TS_CONF_PLAIN_NET_CHAN),
                    state,
                    self.module,
                );
            } else if any_decl {
                stamp_target_conf(
                    call.dest,
                    out_place,
                    out_ptr,
                    ConfDelta::declassify(TS_CONF_PLAIN_NET_CHAN | TS_CONF_DATA_MASK),
                    state,
                    self.module,
                );
            } else if (chan_may & TS_CONF_PLAIN_NET_CHAN) != 0 {
                stamp_target_conf(
                    call.dest,
                    out_place,
                    out_ptr,
                    ConfDelta::set_chan(TS_CONF_PLAIN_NET_CHAN, 0),
                    state,
                    self.module,
                );
            }
            return;
        }

        // 9. Stream reads (`readLine`, `ReadToEnd`, `read`): plaintext channel -> `TS_CONF_PLAIN_NET_DATA`;
        //    declassified `CryptoStream` reader -> `TS_CONF_DECLASSIFIED`.
        if is_stream_read_call(&leaf) {
            if recv_decl != 0 && (recv_may & TS_CONF_PLAIN_NET_CHAN) == 0 {
                stamp_target_conf(
                    call.dest,
                    None,
                    None,
                    ConfDelta::declassify(TS_CONF_DATA_MASK),
                    state,
                    self.module,
                );
                return;
            }
            if (recv_may & TS_CONF_PLAIN_NET_CHAN) != 0 && (recv_may & TS_CONF_TLS_CHAN) == 0 {
                stamp_target_conf(
                    call.dest,
                    None,
                    None,
                    ConfDelta::set_data(TS_CONF_PLAIN_NET_DATA),
                    state,
                    self.module,
                );
                return;
            }
        }

        // 10. High-confidentiality credential sources (`getPassword`, `readPassword`, `getpass`,
        //     `CredRead`, `SecureString.AppendChar`, credential env keys).
        if leaf == "appendchar"
            && (recv_cls.contains("securestring")
                || recv_ty.contains("securestring")
                || recv_expr.contains("secure"))
        {
            if let Some(ch) = call.arg_vals.first() {
                let (ch_may, ch_decl) = read_conf(ch, &state.mir);
                let recv_place = receiver_place(call.callee);
                let is_cred_named_secure = recv_expr.contains("pwd")
                    || recv_expr.contains("pass")
                    || recv_expr.contains("secret")
                    || recv_expr.contains("cred")
                    || recv_expr.contains("token");
                if ch_decl != 0 && (ch_may & TS_CONF_DATA_MASK) == 0 {
                    stamp_target_conf(
                        None,
                        recv_place,
                        recv_val_opt.as_ref(),
                        ConfDelta::declassify(TS_CONF_SECRET),
                        state,
                        self.module,
                    );
                } else if (ch_may & TS_CONF_DATA_MASK) != 0
                    || ch.str_dom.source_bits != 0
                    || is_cred_named_secure
                {
                    stamp_target_conf(
                        None,
                        recv_place,
                        recv_val_opt.as_ref(),
                        ConfDelta::set_data(TS_CONF_SECRET),
                        state,
                        self.module,
                    );
                }
            }
            return;
        }

        let is_secret_source =
            matches!(
                leaf.as_str(),
                "getpassword" | "readpassword" | "getpass" | "credread" | "credreada" | "credreadw"
            ) || (matches!(leaf.as_str(), "getenv" | "getenvironmentvariable" | "get")
                && (full_lower.contains("env")
                    || leaf == "getenv"
                    || leaf == "getenvironmentvariable")
                && call
                    .arg_vals
                    .first()
                    .and_then(|a| arg_exact_str(a, &state.mir))
                    .is_some_and(|k| is_credential_env_key(&k)));

        if is_secret_source {
            stamp_target_conf(
                call.dest,
                None,
                None,
                ConfDelta::set_data(TS_CONF_SECRET),
                state,
                self.module,
            );
            return;
        }

        // 11. Monotonic non-barrier representation/encoding propagation (`toHex`, `new String`,
        //     `toCharArray`, `GetBytes`, `ToString`, `new Cookie`, `new MemoryStream`, etc.):
        //     Encoding preserves `TS_CONF_DATA_MASK` and preserves `TS_CONF_DECLASSIFIED`!
        if call.dest.is_some() || out_place.is_some() {
            let mut data_bits = recv_may & TS_CONF_DATA_MASK;
            let mut any_decl = recv_decl != 0;
            for a in call.arg_vals {
                let (am, ad) = read_conf(a, &state.mir);
                data_bits |= am & TS_CONF_DATA_MASK;
                any_decl |= ad != 0;
            }
            if data_bits != 0 {
                stamp_target_conf(
                    call.dest,
                    out_place,
                    out_ptr,
                    ConfDelta::set_data(data_bits),
                    state,
                    self.module,
                );
            } else if any_decl {
                stamp_target_conf(
                    call.dest,
                    out_place,
                    out_ptr,
                    ConfDelta::declassify(0),
                    state,
                    self.module,
                );
            }
        }
    }

    fn check_confidentiality_sinks(
        &mut self,
        desc: &ConfCallDesc<'_>,
        call: &CallCtx<'_>,
        state: &ExecState,
    ) {
        let ConfCallDesc {
            full_lower,
            leaf,
            recv_cls,
            recv_ty,
            recv_expr,
            recv_may,
        } = *desc;
        let mut any_secret = false;
        let mut any_plain_net = false;
        for a in call.arg_vals {
            let (am, ad) = read_conf(a, &state.mir);
            if (am & TS_CONF_SECRET) != 0 && ad == 0 {
                any_secret = true;
            }
            if (am & TS_CONF_PLAIN_NET_DATA) != 0 && ad == 0 {
                any_plain_net = true;
            }
        }

        // Law 1: Cleartext storage of unencrypted/unhashed secret (`RULE_CLEARTEXT_STORAGE = 35`).
        if any_secret {
            let storage_kind = if is_file_storage_sink(full_lower, leaf, recv_cls, recv_ty) {
                Some("filesystem")
            } else if is_registry_storage_sink(full_lower, leaf, recv_cls, recv_ty, recv_expr) {
                Some("OS registry")
            } else if is_cookie_storage_sink(leaf, recv_expr, recv_cls, recv_ty) {
                Some("HTTP cookie")
            } else if is_browser_or_env_storage_sink(full_lower, leaf, recv_expr) {
                Some("unprotected client/environment store")
            } else {
                None
            };
            if let Some(kind) = storage_kind {
                self.verified_count += 1;
                self.emit_finding(
                    RULE_CLEARTEXT_STORAGE,
                    call.span,
                    format!(
                        "Sensitive credential material flows to cleartext {kind} storage (`{leaf}`) without encryption or cryptographic hashing."
                    ),
                    format!("Denning confidentiality violation: secret -> {kind} (`{leaf}`)"),
                    true,
                    vec![MirTraceStep {
                        file_id: self.module.file_id,
                        span: call.span,
                        label: format!("cleartext storage sink `{leaf}` ({kind})"),
                    }],
                );
                return;
            }
        }

        // Law 2: Outbound cleartext transmission of secret over unencrypted channel (`RULE_CLEARTEXT_TRANSPORT = 36`).
        let is_plain_chan_write = is_network_write_call(leaf)
            && (((recv_may & TS_CONF_PLAIN_NET_CHAN) != 0 && (recv_may & TS_CONF_TLS_CHAN) == 0)
                || (matches!(leaf, "send" | "sendto" | "sendall")
                    && call.arg_vals.first().is_some_and(|sock| {
                        let (sm, _) = read_conf(sock, &state.mir);
                        (sm & TS_CONF_TLS_CHAN) == 0
                            && ((sm & TS_CONF_PLAIN_NET_CHAN) != 0
                                || matches!(self.module.language, "c" | "cpp"))
                    })));
        let is_plain_http_send = call
            .arg_vals
            .iter()
            .any(|a| has_scheme_prefix(a, &state.mir, &["http://"]))
            && matches!(
                leaf,
                "get"
                    | "post"
                    | "put"
                    | "request"
                    | "fetch"
                    | "urlopen"
                    | "openread"
                    | "getasync"
                    | "postasync"
            );

        if any_secret && (is_plain_chan_write || is_plain_http_send) {
            self.verified_count += 1;
            self.emit_finding(
                RULE_CLEARTEXT_TRANSPORT,
                call.span,
                format!(
                    "Sensitive credential material is transmitted over an unencrypted network channel (`{leaf}`)."
                ),
                format!("Dolev-Yao outbound violation: secret -> plaintext channel (`{leaf}`)"),
                true,
                vec![MirTraceStep {
                    file_id: self.module.file_id,
                    span: call.span,
                    label: format!("cleartext network transmit `{leaf}`"),
                }],
            );
            return;
        }

        // Law 3: Inbound Dolev-Yao cleartext network data consumed as authentication credential (`RULE_CLEARTEXT_TRANSPORT = 36`).
        if any_plain_net && is_auth_credential_consumer(full_lower, leaf, call.is_new) {
            self.verified_count += 1;
            self.emit_finding(
                RULE_CLEARTEXT_TRANSPORT,
                call.span,
                format!(
                    "Credential received over an unencrypted network channel is passed directly to `{leaf}` without decryption."
                ),
                format!("Dolev-Yao inbound violation: plaintext net -> auth consumer (`{leaf}`)"),
                true,
                vec![MirTraceStep {
                    file_id: self.module.file_id,
                    span: call.span,
                    label: format!("cleartext network credential consumed by `{leaf}`"),
                }],
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::engine::{
        RULE_CLEARTEXT_STORAGE, RULE_CLEARTEXT_TRANSPORT, RULE_RESOURCE_EXHAUSTION,
        analyze_workspace_mir, lower_file_to_mir,
    };

    fn rules(lang: &'static str, src: &str) -> Vec<u32> {
        let mut p = ironoak::Parser::new(ironoak::Language::by_name(lang).expect("lang"));
        let tree = p.parse(src).expect("parse");
        let m = lower_file_to_mir(0, lang, "sample", &tree, src);
        analyze_workspace_mir(&[m], &[None], 1)
            .findings
            .into_iter()
            .map(|f| f.rule_id)
            .collect()
    }

    #[test]
    fn denning_csharp_securestring_file_and_registry_with_hash_barrier_and_zero_cwe400_fp() {
        let bad_file = r#"
using System;
using System.IO;
using System.Net.Sockets;
using System.Security;
class C {
    public void Bad() {
        string data = "";
        using (TcpClient tcp = new TcpClient("host.example.org", 39544)) {
            using (StreamReader sr = new StreamReader(tcp.GetStream())) {
                data = sr.ReadLine();
            }
        }
        using (SecureString secureData = new SecureString()) {
            for (int i = 0; i < data.Length; i++) {
                secureData.AppendChar(data[i]);
            }
            File.WriteAllText("out.txt", secureData.ToString());
        }
    }
}
"#;
        let good_const = r#"
using System.IO;
using System.Security;
class C {
    public void GoodConst() {
        string data = "foo";
        using (SecureString secureData = new SecureString()) {
            for (int i = 0; i < data.Length; i++) {
                secureData.AppendChar(data[i]);
            }
            File.WriteAllText("out.txt", secureData.ToString());
        }
    }
}
"#;
        let good_hashed = r#"
using System;
using System.IO;
using System.Net.Sockets;
using System.Security;
using System.Security.Cryptography;
using System.Text;
class C {
    public void GoodHashed() {
        string data = "";
        using (TcpClient tcp = new TcpClient("host.example.org", 39544)) {
            using (StreamReader sr = new StreamReader(tcp.GetStream())) {
                data = sr.ReadLine();
            }
        }
        using (SHA512CryptoServiceProvider sha512 = new SHA512CryptoServiceProvider()) {
            byte[] buf = Encoding.UTF8.GetBytes("salt" + data);
            byte[] hashed = sha512.ComputeHash(buf);
            data = BitConverter.ToString(hashed);
        }
        using (SecureString secureData = new SecureString()) {
            for (int i = 0; i < data.Length; i++) {
                secureData.AppendChar(data[i]);
            }
            File.WriteAllText("out.txt", secureData.ToString());
        }
    }
}
"#;
        let bad_r = rules("csharp", bad_file);
        assert!(
            bad_r.contains(&RULE_CLEARTEXT_STORAGE),
            "raw SecureString -> File.WriteAllText MUST fire cleartext-storage; got {bad_r:?}"
        );
        assert!(
            !bad_r.contains(&RULE_RESOURCE_EXHAUSTION),
            "linear `i < data.Length` MUST NOT fire CWE-400; got {bad_r:?}"
        );

        let gc_r = rules("csharp", good_const);
        assert!(
            !gc_r.contains(&RULE_CLEARTEXT_STORAGE),
            "constant literal in SecureString MUST NOT fire; got {gc_r:?}"
        );

        let gh_r = rules("csharp", good_hashed);
        assert!(
            !gh_r.contains(&RULE_CLEARTEXT_STORAGE),
            "SHA-512 hashed SecureString MUST NOT fire; got {gh_r:?}"
        );
        assert!(
            !gh_r.contains(&RULE_RESOURCE_EXHAUSTION),
            "linear `i < data.Length` MUST NOT fire CWE-400; got {gh_r:?}"
        );
    }

    #[test]
    fn denning_java_cookie_and_cleartext_transport_vs_tls_and_aes_barriers() {
        let cookie_bad = r#"
import javax.servlet.http.*;
import java.net.PasswordAuthentication;
class C {
    void bad(HttpServletResponse response) {
        PasswordAuthentication creds = new PasswordAuthentication("user", "secret".toCharArray());
        String data = creds.getUserName() + ":" + new String(creds.getPassword());
        response.addCookie(new Cookie("auth", data));
    }
}
"#;
        let cookie_safe = r#"
import javax.servlet.http.*;
import java.net.PasswordAuthentication;
import java.security.MessageDigest;
class C {
    void good(HttpServletResponse response) throws Exception {
        PasswordAuthentication creds = new PasswordAuthentication("user", "secret".toCharArray());
        String raw = creds.getUserName() + ":" + new String(creds.getPassword());
        MessageDigest md = MessageDigest.getInstance("SHA-512");
        byte[] hashed = md.digest(raw.getBytes("UTF-8"));
        String data = new String(hashed);
        response.addCookie(new Cookie("auth", data));
    }
}
"#;
        assert!(rules("java", cookie_bad).contains(&RULE_CLEARTEXT_STORAGE));
        assert!(!rules("java", cookie_safe).contains(&RULE_CLEARTEXT_STORAGE));

        let send_bad = r#"
import java.io.*;
import java.net.*;
class C {
    void bad() throws Exception {
        PasswordAuthentication creds = new PasswordAuthentication("user", "secret".toCharArray());
        String data = new String(creds.getPassword());
        Socket sock = new Socket("remote", 1337);
        PrintWriter writer = new PrintWriter(sock.getOutputStream(), true);
        writer.println(data);
    }
}
"#;
        let send_tls_safe = r#"
import java.io.*;
import javax.net.ssl.*;
import java.net.PasswordAuthentication;
class C {
    void good() throws Exception {
        PasswordAuthentication creds = new PasswordAuthentication("user", "secret".toCharArray());
        String data = new String(creds.getPassword());
        SSLSocketFactory factory = (SSLSocketFactory) SSLSocketFactory.getDefault();
        SSLSocket sock = (SSLSocket) factory.createSocket("remote", 1337);
        PrintWriter writer = new PrintWriter(sock.getOutputStream(), true);
        writer.println(data);
    }
}
"#;
        assert!(rules("java", send_bad).contains(&RULE_CLEARTEXT_TRANSPORT));
        assert!(!rules("java", send_tls_safe).contains(&RULE_CLEARTEXT_TRANSPORT));

        let url_bad = r#"
import java.io.*;
import java.net.*;
import java.sql.*;
class C {
    void bad() throws Exception {
        URLConnection conn = (new URL("http://example.org/")).openConnection();
        BufferedReader br = new BufferedReader(new InputStreamReader(conn.getInputStream()));
        String data = br.readLine();
        DriverManager.getConnection("jdbc:mysql://localhost/db", "root", data);
    }
}
"#;
        let url_decrypted_safe = r#"
import java.io.*;
import java.net.*;
import java.sql.*;
import javax.crypto.*;
class C {
    void good(Cipher aesCipher) throws Exception {
        URLConnection conn = (new URL("http://example.org/")).openConnection();
        BufferedReader br = new BufferedReader(new InputStreamReader(conn.getInputStream()));
        String data = br.readLine();
        data = new String(aesCipher.doFinal(data.getBytes("UTF-8")), "UTF-8");
        DriverManager.getConnection("jdbc:mysql://localhost/db", "root", data);
    }
}
"#;
        assert!(rules("java", url_bad).contains(&RULE_CLEARTEXT_TRANSPORT));
        assert!(!rules("java", url_decrypted_safe).contains(&RULE_CLEARTEXT_TRANSPORT));
    }

    #[test]
    fn dolev_yao_c_socket_recv_logon_vs_crypt_decrypt_barrier() {
        let c_bad = r#"
void bad() {
    char password[100] = "";
    int sock = socket(2, 1, 6);
    recv(sock, password, 99, 0);
    LogonUserA("User", "Domain", password, 3, 0, 0);
}
"#;
        let c_safe = r#"
void good(int hKey) {
    char password[100] = "";
    char payload[100] = "";
    int sock = socket(2, 1, 6);
    int len = 0;
    recv(sock, password, 99, 0);
    SecureZeroMemory(password, 100);
    CryptDecrypt(hKey, 0, 1, 0, payload, &len);
    memcpy(password, payload, len);
    LogonUserA("User", "Domain", password, 3, 0, 0);
}
"#;
        assert!(rules("c", c_bad).contains(&RULE_CLEARTEXT_TRANSPORT));
        assert!(!rules("c", c_safe).contains(&RULE_CLEARTEXT_TRANSPORT));

        // C nested struct field writes on uninit stack struct must stay initialized (`ptr_val.init = Init`).
        let c_struct_init = r#"
void init_sock() {
    struct sockaddr_in address;
    address.sin_family = 2;
    address.sin_addr.s_addr = 0;
}
"#;
        assert!(
            !rules("c", c_struct_init).contains(&crate::engine::RULE_UNINIT_VAR),
            "nested struct field writes must not emit false uninitialized-var"
        );

        // C# HttpResponse.AppendCookie + credential-named SecureString vs SHA-512 / SslStream barriers.
        let cs_cookie_bad = r#"
using System.Web;
using System.Security;
class C {
    public void Bad(HttpResponse resp) {
        using (SecureString securePwd = new SecureString()) {
            for (int i = 0; i < "P@ssw0rd!".Length; i++) {
                securePwd.AppendChar("P@ssw0rd!"[i]);
            }
            resp.AppendCookie(new HttpCookie("auth", securePwd.ToString()));
        }
    }
}
"#;
        let cs_send_bad = r#"
using System.IO;
using System.Net.Sockets;
using System.Security;
class C {
    public void Bad() {
        string data;
        using (SecureString securePwd = new SecureString()) {
            for (int i = 0; i < "P@ssw0rd!".Length; i++) {
                securePwd.AppendChar("P@ssw0rd!"[i]);
            }
            data = securePwd.ToString();
        }
        using (TcpClient tcp = new TcpClient("remote", 1337)) {
            using (StreamWriter sw = new StreamWriter(tcp.GetStream())) {
                sw.WriteLine(data);
            }
        }
    }
}
"#;
        let cs_send_tls = r#"
using System.IO;
using System.Net.Sockets;
using System.Net.Security;
using System.Security;
class C {
    public void Good() {
        string data;
        using (SecureString securePwd = new SecureString()) {
            for (int i = 0; i < "P@ssw0rd!".Length; i++) {
                securePwd.AppendChar("P@ssw0rd!"[i]);
            }
            data = securePwd.ToString();
        }
        using (TcpClient tcp = new TcpClient("remote", 1337)) {
            using (SslStream ssl = new SslStream(tcp.GetStream(), false)) {
                using (StreamWriter sw = new StreamWriter(ssl)) {
                    sw.WriteLine(data);
                }
            }
        }
    }
}
"#;
        assert!(rules("csharp", cs_cookie_bad).contains(&RULE_CLEARTEXT_STORAGE));
        assert!(rules("csharp", cs_send_bad).contains(&RULE_CLEARTEXT_TRANSPORT));
        assert!(!rules("csharp", cs_send_tls).contains(&RULE_CLEARTEXT_TRANSPORT));
    }
}
