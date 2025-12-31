//! SHA256 chip column layout
//!
//! Defines the trace column structure for the SHA-256 crypto chip.
//! Each row represents one SHA-256 compression round (64 rounds per hash).

/// Total number of columns in SHA256 chip trace
pub const TOTAL_SHA256_COLUMNS: usize = 120;

/// SHA256 chip column indices
#[derive(Debug, Clone, Copy)]
pub struct Sha256Columns;

impl Sha256Columns {
    // ==================== Cross-Chip Interface (2 cols) ====================

    /// Links to CPU chip syscall ID (for cross-chip permutation)
    pub const SYSCALL_ID: usize = 0;

    /// Flag: 1 if first round (t=0), 0 otherwise
    pub const IS_FIRST_ROUND: usize = 1;

    // ==================== Round State (16 cols: 8 words × 2 limbs) ====================

    pub const A_LO: usize = 2;
    pub const A_HI: usize = 3;
    pub const B_LO: usize = 4;
    pub const B_HI: usize = 5;
    pub const C_LO: usize = 6;
    pub const C_HI: usize = 7;
    pub const D_LO: usize = 8;
    pub const D_HI: usize = 9;
    pub const E_LO: usize = 10;
    pub const E_HI: usize = 11;
    pub const F_LO: usize = 12;
    pub const F_HI: usize = 13;
    pub const G_LO: usize = 14;
    pub const G_HI: usize = 15;
    pub const H_LO: usize = 16;
    pub const H_HI: usize = 17;

    // ==================== Round Constants & Message Schedule (4 cols) ====================

    pub const K_LO: usize = 18;
    pub const K_HI: usize = 19;
    pub const W_LO: usize = 20;
    pub const W_HI: usize = 21;

    // ==================== Σ1(e) Gadget Witnesses (16 cols) ====================
    // ROTR6, ROTR11, ROTR25 with decomposition witnesses

    pub const SIGMA1_ROTR6_LO: usize = 22;
    pub const SIGMA1_ROTR6_HI: usize = 23;
    pub const SIGMA1_ROTR11_LO: usize = 24;
    pub const SIGMA1_ROTR11_HI: usize = 25;
    pub const SIGMA1_ROTR25_LO: usize = 26;
    pub const SIGMA1_ROTR25_HI: usize = 27;

    // XOR intermediate values
    pub const SIGMA1_XOR_TEMP1_LO: usize = 28;
    pub const SIGMA1_XOR_TEMP1_HI: usize = 29;
    pub const SIGMA1_RESULT_LO: usize = 30;
    pub const SIGMA1_RESULT_HI: usize = 31;

    // ROTR decomposition witnesses (q, r values)
    pub const SIGMA1_AUX_START: usize = 32;
    pub const SIGMA1_AUX_END: usize = 37;   // 6 aux values

    // ==================== Σ0(a) Gadget Witnesses (16 cols) ====================
    // ROTR2, ROTR13, ROTR22 with decomposition witnesses

    pub const SIGMA0_ROTR2_LO: usize = 38;
    pub const SIGMA0_ROTR2_HI: usize = 39;
    pub const SIGMA0_ROTR13_LO: usize = 40;
    pub const SIGMA0_ROTR13_HI: usize = 41;
    pub const SIGMA0_ROTR22_LO: usize = 42;
    pub const SIGMA0_ROTR22_HI: usize = 43;

    pub const SIGMA0_XOR_TEMP1_LO: usize = 44;
    pub const SIGMA0_XOR_TEMP1_HI: usize = 45;
    pub const SIGMA0_RESULT_LO: usize = 46;
    pub const SIGMA0_RESULT_HI: usize = 47;

    pub const SIGMA0_AUX_START: usize = 48;
    pub const SIGMA0_AUX_END: usize = 53;   // 6 aux values

    // ==================== Ch(e,f,g) Gadget Witnesses (16 cols) ====================

    pub const CH_E_AND_F_LO: usize = 54;
    pub const CH_E_AND_F_HI: usize = 55;
    pub const CH_NOT_E_LO: usize = 56;
    pub const CH_NOT_E_HI: usize = 57;
    pub const CH_NOT_E_AND_G_LO: usize = 58;
    pub const CH_NOT_E_AND_G_HI: usize = 59;
    pub const CH_RESULT_LO: usize = 60;
    pub const CH_RESULT_HI: usize = 61;

    // Byte decomposition witnesses
    pub const CH_AUX_START: usize = 62;
    pub const CH_AUX_END: usize = 69;   // 8 aux values (byte decompositions)

    // ==================== Maj(a,b,c) Gadget Witnesses (16 cols) ====================

    pub const MAJ_A_AND_B_LO: usize = 70;
    pub const MAJ_A_AND_B_HI: usize = 71;
    pub const MAJ_A_AND_C_LO: usize = 72;
    pub const MAJ_A_AND_C_HI: usize = 73;
    pub const MAJ_B_AND_C_LO: usize = 74;
    pub const MAJ_B_AND_C_HI: usize = 75;
    pub const MAJ_RESULT_LO: usize = 76;
    pub const MAJ_RESULT_HI: usize = 77;

    pub const MAJ_AUX_START: usize = 78;
    pub const MAJ_AUX_END: usize = 85;   // 8 aux values

    // ==================== T1 Computation (12 cols) ====================
    // T1 = h + Σ1(e) + Ch(e,f,g) + K[t] + W[t]

    pub const T1_UNNORM_LO: usize = 86;
    pub const T1_UNNORM_HI: usize = 87;
    pub const T1_NORM_LO: usize = 88;
    pub const T1_NORM_HI: usize = 89;
    pub const T1_CARRY: usize = 90;

    // Intermediate addition witnesses
    pub const T1_AUX_START: usize = 91;
    pub const T1_AUX_END: usize = 97;   // 7 aux values

    // ==================== T2 Computation (12 cols) ====================
    // T2 = Σ0(a) + Maj(a,b,c)

    pub const T2_UNNORM_LO: usize = 98;
    pub const T2_UNNORM_HI: usize = 99;
    pub const T2_NORM_LO: usize = 100;
    pub const T2_NORM_HI: usize = 101;
    pub const T2_CARRY: usize = 102;

    pub const T2_AUX_START: usize = 103;
    pub const T2_AUX_END: usize = 109;   // 7 aux values

    // ==================== Next Round State (10 cols) ====================
    // For linking round t to round t+1

    pub const NEXT_A_LO: usize = 110;
    pub const NEXT_A_HI: usize = 111;
    pub const NEXT_E_LO: usize = 112;
    pub const NEXT_E_HI: usize = 113;

    // Normalization witnesses for next state
    pub const NEXT_STATE_AUX_START: usize = 114;
    pub const NEXT_STATE_AUX_END: usize = 119;   // 6 aux values

    // Total: 120 columns
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_column_count() {
        // Verify we're using exactly 120 columns
        assert_eq!(TOTAL_SHA256_COLUMNS, 120);

        // Verify last column index
        assert_eq!(Sha256Columns::NEXT_STATE_AUX_END, 119);
    }

    #[test]
    fn test_no_column_overlap() {
        // Spot check that column ranges don't overlap
        assert!(Sha256Columns::IS_FIRST_ROUND < Sha256Columns::A_LO);
        assert!(Sha256Columns::H_HI < Sha256Columns::K_LO);
        assert!(Sha256Columns::W_HI < Sha256Columns::SIGMA1_ROTR6_LO);
        assert!(Sha256Columns::SIGMA1_AUX_END < Sha256Columns::SIGMA0_ROTR2_LO);
        assert!(Sha256Columns::SIGMA0_AUX_END < Sha256Columns::CH_E_AND_F_LO);
        assert!(Sha256Columns::CH_AUX_END < Sha256Columns::MAJ_A_AND_B_LO);
        assert!(Sha256Columns::MAJ_AUX_END < Sha256Columns::T1_UNNORM_LO);
        assert!(Sha256Columns::T1_AUX_END < Sha256Columns::T2_UNNORM_LO);
        assert!(Sha256Columns::T2_AUX_END < Sha256Columns::NEXT_A_LO);
    }
}
