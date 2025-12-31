//! Cross-chip communication interface
//!
//! Defines types and protocols for linking the SHA256 crypto chip with
//! the CPU chip via permutation arguments (LogUp).

/// Syscall event linking CPU chip to crypto chip
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SyscallEvent {
    /// Unique identifier for this syscall (links CPU ↔ SHA256 chip)
    pub syscall_id: u64,

    /// Input message bytes
    pub input: Vec<u8>,

    /// Output hash (32 bytes)
    pub output: [u8; 32],
}

/// Crypto chip interface trait
///
/// Defines the contract between CPU chip and crypto chips.
/// Used for cross-chip permutation arguments.
pub trait CryptoChipInterface {
    /// Generate trace rows for a crypto operation
    ///
    /// Takes a syscall event and produces trace rows that:
    /// 1. Compute the crypto operation (e.g., SHA-256 hash)
    /// 2. Include syscall_id for cross-chip linking
    /// 3. Record input/output for permutation argument
    fn generate_trace(&self, event: &SyscallEvent) -> Result<Vec<Vec<u64>>, String>;

    /// Number of trace columns in this crypto chip
    fn num_columns(&self) -> usize;

    /// Number of trace rows per operation
    ///
    /// For SHA-256: 64 rows (one per compression round)
    fn rows_per_operation(&self) -> usize;
}

/// LogUp permutation tuple for cross-chip verification
///
/// CPU and crypto chips both record these tuples:
/// - CPU records (syscall_id, input, expected_output)
/// - Crypto chip records (syscall_id, input, computed_output)
/// - Verifier checks: sum(1/(α + CPU_tuple)) == sum(1/(α + Crypto_tuple))
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LogUpTuple {
    pub syscall_id: u64,
    pub input_hash: u64,   // Commitment to input bytes
    pub output_hash: u64,  // Commitment to output bytes
}

impl LogUpTuple {
    /// Create a new LogUp tuple from syscall event
    pub fn from_syscall(event: &SyscallEvent) -> Self {
        Self {
            syscall_id: event.syscall_id,
            input_hash: Self::hash_bytes(&event.input),
            output_hash: Self::hash_bytes(&event.output),
        }
    }

    /// Simple hash function for bytes (Poseidon2 in practice)
    fn hash_bytes(bytes: &[u8]) -> u64 {
        // Placeholder: In zkir-prover, this would use Poseidon2
        // For now, just use a simple sum (NOT cryptographically secure)
        bytes.iter().map(|&b| b as u64).sum()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_syscall_event_creation() {
        let event = SyscallEvent {
            syscall_id: 42,
            input: b"hello".to_vec(),
            output: [0u8; 32],
        };

        assert_eq!(event.syscall_id, 42);
        assert_eq!(event.input, b"hello");
    }

    #[test]
    fn test_logup_tuple() {
        let event = SyscallEvent {
            syscall_id: 123,
            input: b"test".to_vec(),
            output: [0u8; 32],
        };

        let tuple = LogUpTuple::from_syscall(&event);
        assert_eq!(tuple.syscall_id, 123);

        // Verify hash is deterministic
        let tuple2 = LogUpTuple::from_syscall(&event);
        assert_eq!(tuple.input_hash, tuple2.input_hash);
        assert_eq!(tuple.output_hash, tuple2.output_hash);
    }
}
