//! Denning-Dolev-Yao Dual-Lattice Confidentiality Constants & Pure Policy Classifiers.
//!
//! Defines the orthogonal bitmask lattice shared between `maple-value` and `maple-mir`:
//! - `TS_CONF_SECRET`: high-confidentiality credential material (OR-joined may-secret)
//! - `TS_CONF_PLAIN_NET_DATA` / `TS_CONF_PLAIN_NET_CHAN` / `TS_CONF_TLS_CHAN`: Dolev-Yao
//!   network channel confidentiality states
//! - `TS_CONF_DECLASSIFIED`: cryptographic confidentiality barrier (AND-joined must-safe)
//! - `TS_LINEAR_LEN`: linear resident-buffer length bound (AND-joined must-safe)

/// Must-safe bit (`ts_must_safe`, AND-joined across CFG edges) marking an integer derived from
/// an already-in-memory buffer/string/collection length (`s.Length`, `s.length()`, `strlen(s)`,
/// `len(s)`). Iterating up to an already-resident buffer's own length is O(|s|) linear traversal,
/// not an amplifying CWE-400 integer loop bound.
pub const TS_LINEAR_LEN: u64 = 1u64 << 56;

/// Denning confidentiality bit (`typestate`, OR-joined): high-confidentiality secret/credential.
pub const TS_CONF_SECRET: u64 = 1u64 << 57;

/// Dolev-Yao confidentiality bit (`typestate`, OR-joined): data read from a cleartext network channel.
pub const TS_CONF_PLAIN_NET_DATA: u64 = 1u64 << 58;

/// Dolev-Yao channel bit (`typestate`, OR-joined): unencrypted network socket/connection/stream handle.
pub const TS_CONF_PLAIN_NET_CHAN: u64 = 1u64 << 59;

/// Dolev-Yao channel bit (`typestate`, OR-joined): TLS/SSL-encrypted network channel handle.
pub const TS_CONF_TLS_CHAN: u64 = 1u64 << 60;

/// Bitmask of confidentiality data provenance bits (secret or cleartext network data).
pub const TS_CONF_DATA_MASK: u64 = TS_CONF_SECRET | TS_CONF_PLAIN_NET_DATA;

/// Bitmask of all Denning-Dolev-Yao confidentiality bits in `typestate`.
pub const TS_CONF_MASK: u64 =
    TS_CONF_SECRET | TS_CONF_PLAIN_NET_DATA | TS_CONF_PLAIN_NET_CHAN | TS_CONF_TLS_CHAN;

/// Must-safe bit (`ts_must_safe`, AND-joined): value cryptographically encrypted, decrypted, or hashed.
pub const TS_CONF_DECLASSIFIED: u64 = 1u64 << 57;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn confidentiality_bits_are_disjoint() {
        assert_eq!(TS_CONF_SECRET & TS_CONF_PLAIN_NET_DATA, 0);
        assert_eq!(TS_CONF_PLAIN_NET_CHAN & TS_CONF_TLS_CHAN, 0);
        assert_eq!(TS_CONF_DATA_MASK, TS_CONF_SECRET | TS_CONF_PLAIN_NET_DATA);
        assert_eq!(
            TS_CONF_MASK,
            TS_CONF_SECRET | TS_CONF_PLAIN_NET_DATA | TS_CONF_PLAIN_NET_CHAN | TS_CONF_TLS_CHAN
        );
    }
}
