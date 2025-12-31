//! Witness to trace conversion for SHA256 crypto chip
//!
//! Converts zkir-crypto witness data (from gadgets) into trace rows
//! suitable for multi-chip STARK proving.

use crate::gadgets::sha256_2limb::{Sha256HashWitness, Sha256Hash2Limb};
use super::columns::{Sha256Columns, TOTAL_SHA256_COLUMNS};
use super::interface::{CryptoChipInterface, SyscallEvent};

/// Single trace row for SHA256 chip (120 columns)
pub type Sha256TraceRow = Vec<u64>;

/// Complete SHA256 chip trace (multiple rows)
#[derive(Debug, Clone)]
pub struct Sha256ChipTrace {
    /// Trace rows (64 rows per hash)
    pub rows: Vec<Sha256TraceRow>,

    /// Syscall ID linking to CPU chip
    pub syscall_id: u64,

    /// Number of SHA-256 hashes in this trace
    pub num_hashes: usize,
}

impl Sha256ChipTrace {
    /// Create a new empty trace
    pub fn new(syscall_id: u64) -> Self {
        Self {
            rows: Vec::new(),
            syscall_id,
            num_hashes: 0,
        }
    }

    /// Add a hash to the trace (64 rounds)
    pub fn add_hash_rounds(&mut self, rounds: Vec<Sha256TraceRow>) {
        assert_eq!(rounds.len(), 64, "SHA-256 has exactly 64 rounds");
        self.rows.extend(rounds);
        self.num_hashes += 1;
    }

    /// Total number of trace rows
    pub fn num_rows(&self) -> usize {
        self.rows.len()
    }

    /// Get row at index
    pub fn get_row(&self, idx: usize) -> Option<&Sha256TraceRow> {
        self.rows.get(idx)
    }
}

/// Convert SHA-256 witness to trace rows
///
/// Takes a complete SHA-256 hash witness and produces 64 trace rows
/// (one per compression round), each with 120 columns.
///
/// # Arguments
///
/// * `witness` - Complete SHA-256 witness from gadget
/// * `syscall_id` - ID linking this trace to CPU chip syscall
///
/// # Returns
///
/// Vector of 64 trace rows, each with 120 field elements
pub fn witness_to_trace(
    witness: &Sha256HashWitness,
    syscall_id: u64,
) -> Result<Vec<Sha256TraceRow>, String> {
    let mut trace_rows = Vec::new();

    // Process each round (64 rounds per hash block)
    for (round_idx, round_witness) in witness.round_witnesses.iter().enumerate() {
        let mut row = vec![0u64; TOTAL_SHA256_COLUMNS];

        // ==================== Cross-Chip Interface ====================
        row[Sha256Columns::SYSCALL_ID] = syscall_id;
        row[Sha256Columns::IS_FIRST_ROUND] = if round_idx == 0 { 1 } else { 0 };

        // ==================== Round State ====================
        row[Sha256Columns::A_LO] = round_witness.a_lo;
        row[Sha256Columns::A_HI] = round_witness.a_hi;
        row[Sha256Columns::B_LO] = round_witness.b_lo;
        row[Sha256Columns::B_HI] = round_witness.b_hi;
        row[Sha256Columns::C_LO] = round_witness.c_lo;
        row[Sha256Columns::C_HI] = round_witness.c_hi;
        row[Sha256Columns::D_LO] = round_witness.d_lo;
        row[Sha256Columns::D_HI] = round_witness.d_hi;
        row[Sha256Columns::E_LO] = round_witness.e_lo;
        row[Sha256Columns::E_HI] = round_witness.e_hi;
        row[Sha256Columns::F_LO] = round_witness.f_lo;
        row[Sha256Columns::F_HI] = round_witness.f_hi;
        row[Sha256Columns::G_LO] = round_witness.g_lo;
        row[Sha256Columns::G_HI] = round_witness.g_hi;
        row[Sha256Columns::H_LO] = round_witness.h_lo;
        row[Sha256Columns::H_HI] = round_witness.h_hi;

        // ==================== Round Constants & Message Schedule ====================
        row[Sha256Columns::K_LO] = round_witness.k_lo;
        row[Sha256Columns::K_HI] = round_witness.k_hi;
        row[Sha256Columns::W_LO] = round_witness.w_lo;
        row[Sha256Columns::W_HI] = round_witness.w_hi;

        // ==================== Σ1(e) Intermediate Values ====================
        row[Sha256Columns::SIGMA1_RESULT_LO] = round_witness.sigma1_e_lo;
        row[Sha256Columns::SIGMA1_RESULT_HI] = round_witness.sigma1_e_hi;

        // TODO: Extract ROTR decomposition witnesses from Sigma1Witness
        // For now, these are computed on-the-fly (will add auxiliary witness extraction)
        // row[Sha256Columns::SIGMA1_ROTR6_LO] = ...;
        // row[Sha256Columns::SIGMA1_ROTR6_HI] = ...;
        // ... etc

        // ==================== Σ0(a) Intermediate Values ====================
        row[Sha256Columns::SIGMA0_RESULT_LO] = round_witness.sigma0_a_lo;
        row[Sha256Columns::SIGMA0_RESULT_HI] = round_witness.sigma0_a_hi;

        // ==================== Ch(e,f,g) Intermediate Values ====================
        row[Sha256Columns::CH_RESULT_LO] = round_witness.ch_efg_lo;
        row[Sha256Columns::CH_RESULT_HI] = round_witness.ch_efg_hi;

        // ==================== Maj(a,b,c) Intermediate Values ====================
        row[Sha256Columns::MAJ_RESULT_LO] = round_witness.maj_abc_lo;
        row[Sha256Columns::MAJ_RESULT_HI] = round_witness.maj_abc_hi;

        // ==================== T1 Computation ====================
        row[Sha256Columns::T1_NORM_LO] = round_witness.t1_lo;
        row[Sha256Columns::T1_NORM_HI] = round_witness.t1_hi;

        // TODO: Extract unnormalized T1 and carry witnesses
        // row[Sha256Columns::T1_UNNORM_LO] = ...;
        // row[Sha256Columns::T1_CARRY] = ...;

        // ==================== T2 Computation ====================
        row[Sha256Columns::T2_NORM_LO] = round_witness.t2_lo;
        row[Sha256Columns::T2_NORM_HI] = round_witness.t2_hi;

        // ==================== Next Round State ====================
        row[Sha256Columns::NEXT_A_LO] = round_witness.new_a_lo;
        row[Sha256Columns::NEXT_A_HI] = round_witness.new_a_hi;
        row[Sha256Columns::NEXT_E_LO] = round_witness.new_e_lo;
        row[Sha256Columns::NEXT_E_HI] = round_witness.new_e_hi;

        trace_rows.push(row);
    }

    // Verify we have exactly 64 rounds per hash block
    let expected_rounds = witness.num_blocks * 64;
    if trace_rows.len() != expected_rounds {
        return Err(format!(
            "Expected {} rounds, got {}",
            expected_rounds,
            trace_rows.len()
        ));
    }

    Ok(trace_rows)
}

/// SHA256 crypto chip implementation
pub struct Sha256CryptoChip {
    hasher: Sha256Hash2Limb,
}

impl Sha256CryptoChip {
    /// Create a new SHA256 crypto chip
    pub fn new() -> Self {
        Self {
            hasher: Sha256Hash2Limb::new(),
        }
    }
}

impl CryptoChipInterface for Sha256CryptoChip {
    fn generate_trace(&self, event: &SyscallEvent) -> Result<Vec<Vec<u64>>, String> {
        // Generate witness from input message
        let witness = self.hasher.generate_witness_full(&event.input)?;

        // Verify output matches expected hash
        let computed_hash: Vec<u8> = witness
            .final_hash
            .iter()
            .flat_map(|&word| word.to_be_bytes())
            .collect();

        if computed_hash.as_slice() != &event.output {
            return Err(format!(
                "Hash mismatch: expected {:?}, got {:?}",
                event.output, computed_hash
            ));
        }

        // Convert witness to trace rows
        witness_to_trace(&witness, event.syscall_id)
    }

    fn num_columns(&self) -> usize {
        TOTAL_SHA256_COLUMNS
    }

    fn rows_per_operation(&self) -> usize {
        64 // SHA-256 has 64 compression rounds
    }
}

impl Default for Sha256CryptoChip {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_empty_trace() {
        let trace = Sha256ChipTrace::new(42);
        assert_eq!(trace.syscall_id, 42);
        assert_eq!(trace.num_hashes, 0);
        assert_eq!(trace.num_rows(), 0);
    }

    #[test]
    fn test_witness_to_trace_abc() {
        let hasher = Sha256Hash2Limb::new();
        let witness = hasher.generate_witness_full(b"abc").unwrap();

        let trace = witness_to_trace(&witness, 123).unwrap();

        // Should have 64 rounds
        assert_eq!(trace.len(), 64);

        // Each row should have 120 columns
        for row in &trace {
            assert_eq!(row.len(), TOTAL_SHA256_COLUMNS);
        }

        // First round should be marked
        assert_eq!(trace[0][Sha256Columns::IS_FIRST_ROUND], 1);
        assert_eq!(trace[0][Sha256Columns::SYSCALL_ID], 123);

        // Other rounds should not be first
        for i in 1..64 {
            assert_eq!(trace[i][Sha256Columns::IS_FIRST_ROUND], 0);
            assert_eq!(trace[i][Sha256Columns::SYSCALL_ID], 123);
        }
    }

    #[test]
    fn test_crypto_chip_interface() {
        let chip = Sha256CryptoChip::new();

        assert_eq!(chip.num_columns(), 120);
        assert_eq!(chip.rows_per_operation(), 64);
    }

    #[test]
    fn test_crypto_chip_generate_trace() {
        let chip = Sha256CryptoChip::new();

        // SHA-256("abc") = ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
        let expected_hash = [
            0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea,
            0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
            0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c,
            0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad,
        ];

        let event = SyscallEvent {
            syscall_id: 999,
            input: b"abc".to_vec(),
            output: expected_hash,
        };

        let trace = chip.generate_trace(&event).unwrap();

        assert_eq!(trace.len(), 64);
        assert_eq!(trace[0][Sha256Columns::SYSCALL_ID], 999);
    }

    #[test]
    fn test_crypto_chip_hash_mismatch() {
        let chip = Sha256CryptoChip::new();

        let wrong_hash = [0u8; 32]; // Wrong expected output

        let event = SyscallEvent {
            syscall_id: 1,
            input: b"abc".to_vec(),
            output: wrong_hash,
        };

        let result = chip.generate_trace(&event);
        assert!(result.is_err());
        assert!(result.unwrap_err().contains("Hash mismatch"));
    }

    #[test]
    fn test_trace_row_structure() {
        let hasher = Sha256Hash2Limb::new();
        let witness = hasher.generate_witness_full(b"test").unwrap();
        let trace = witness_to_trace(&witness, 0).unwrap();

        // Verify first round has initial state
        let first_row = &trace[0];

        // SHA-256 initial state H[0] = 0x6a09e667
        let h0_lo = first_row[Sha256Columns::A_LO];
        let h0_hi = first_row[Sha256Columns::A_HI];
        let h0_reconstructed = (h0_lo as u32) | ((h0_hi as u32) << 16);
        assert_eq!(h0_reconstructed, 0x6a09e667);

        // Verify K and W are populated
        assert!(first_row[Sha256Columns::K_LO] > 0 || first_row[Sha256Columns::K_HI] > 0);
        assert!(first_row[Sha256Columns::W_LO] > 0 || first_row[Sha256Columns::W_HI] > 0);
    }
}
