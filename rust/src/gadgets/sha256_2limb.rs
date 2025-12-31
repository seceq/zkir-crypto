//! SHA-256 composite function witness generation for 2-limb representation
//!
//! This module implements witness generation for SHA-256 building block functions:
//! - Ch (Choice): Ch(e, f, g) = (e AND f) XOR (NOT e AND g)
//! - Maj (Majority): Maj(a, b, c) = (a AND b) XOR (a AND c) XOR (b AND c)
//! - Σ0 (Upper Sigma 0): ROTR2(a) XOR ROTR13(a) XOR ROTR22(a)
//! - Σ1 (Upper Sigma 1): ROTR6(e) XOR ROTR11(e) XOR ROTR25(e)
//! - σ0 (Lower Sigma 0): ROTR7(x) XOR ROTR18(x) XOR SHR3(x)
//! - σ1 (Lower Sigma 1): ROTR17(x) XOR ROTR19(x) XOR SHR10(x)
//!
//! These composite gadgets combine primitive operations and demonstrate
//! how witness generation composes.

use super::{
    bitwise_2limb::{And16, Not16, Xor16},
    rotr_2limb::Rotr2Limb,
    shr_2limb::Shr2Limb,
    Gadget,
};

// ============================================================================
// Ch (Choice) Function
// ============================================================================

/// Ch(e, f, g) = (e AND f) XOR (NOT e AND g)
///
/// "Choose": if e then f else g (bitwise)
///
/// Wire count: Composed from 2 AND16 + 1 NOT16 + 1 XOR16
pub struct Ch2Limb {}

impl Ch2Limb {
    /// Create a new Ch function gadget
    pub fn new() -> Self {
        Self {}
    }

    /// Generate witness for Ch function
    ///
    /// Inputs: [e_lo, e_hi, f_lo, f_hi, g_lo, g_hi] (6 limbs = 3 words)
    /// Outputs: [ch_lo, ch_hi] (2 limbs = 1 word)
    ///
    /// Returns complete witness including all intermediate values
    pub fn generate_witness_full(&self, inputs: &[u64]) -> Result<ChWitness, String> {
        if inputs.len() != 6 {
            return Err(format!("Expected 6 inputs, got {}", inputs.len()));
        }

        let e_lo = inputs[0];
        let e_hi = inputs[1];
        let f_lo = inputs[2];
        let f_hi = inputs[3];
        let g_lo = inputs[4];
        let g_hi = inputs[5];

        // Step 1: e AND f
        let and1_lo = And16::new();
        let w_and1_lo = and1_lo.generate_witness(&[e_lo, f_lo])?;
        let e_and_f_lo = w_and1_lo[2];

        let and1_hi = And16::new();
        let w_and1_hi = and1_hi.generate_witness(&[e_hi, f_hi])?;
        let e_and_f_hi = w_and1_hi[2];

        // Step 2: NOT e
        let not_lo = Not16::new();
        let w_not_lo = not_lo.generate_witness(&[e_lo])?;
        let not_e_lo = w_not_lo[1];

        let not_hi = Not16::new();
        let w_not_hi = not_hi.generate_witness(&[e_hi])?;
        let not_e_hi = w_not_hi[1];

        // Step 3: NOT e AND g
        let and2_lo = And16::new();
        let w_and2_lo = and2_lo.generate_witness(&[not_e_lo, g_lo])?;
        let not_e_and_g_lo = w_and2_lo[2];

        let and2_hi = And16::new();
        let w_and2_hi = and2_hi.generate_witness(&[not_e_hi, g_hi])?;
        let not_e_and_g_hi = w_and2_hi[2];

        // Step 4: (e AND f) XOR (NOT e AND g)
        let xor_lo = Xor16::new();
        let w_xor_lo = xor_lo.generate_witness(&[e_and_f_lo, not_e_and_g_lo])?;
        let ch_lo = w_xor_lo[2];

        let xor_hi = Xor16::new();
        let w_xor_hi = xor_hi.generate_witness(&[e_and_f_hi, not_e_and_g_hi])?;
        let ch_hi = w_xor_hi[2];

        Ok(ChWitness {
            // Inputs
            e_lo,
            e_hi,
            f_lo,
            f_hi,
            g_lo,
            g_hi,
            // Outputs
            ch_lo,
            ch_hi,
            // Intermediate values
            e_and_f_lo,
            e_and_f_hi,
            not_e_lo,
            not_e_hi,
            not_e_and_g_lo,
            not_e_and_g_hi,
        })
    }
}

/// Complete witness for Ch function
#[derive(Debug, Clone)]
pub struct ChWitness {
    // Inputs (3 words = 6 limbs)
    pub e_lo: u64,
    pub e_hi: u64,
    pub f_lo: u64,
    pub f_hi: u64,
    pub g_lo: u64,
    pub g_hi: u64,
    // Outputs (1 word = 2 limbs)
    pub ch_lo: u64,
    pub ch_hi: u64,
    // Intermediate values
    pub e_and_f_lo: u64,
    pub e_and_f_hi: u64,
    pub not_e_lo: u64,
    pub not_e_hi: u64,
    pub not_e_and_g_lo: u64,
    pub not_e_and_g_hi: u64,
}

// ============================================================================
// Maj (Majority) Function
// ============================================================================

/// Maj(a, b, c) = (a AND b) XOR (a AND c) XOR (b AND c)
///
/// "Majority": output bit is set if majority of input bits are set
///
/// Wire count: Composed from 3 AND16 + 2 XOR16
pub struct Maj2Limb {}

impl Maj2Limb {
    /// Create a new Maj function gadget
    pub fn new() -> Self {
        Self {}
    }

    /// Generate witness for Maj function
    ///
    /// Inputs: [a_lo, a_hi, b_lo, b_hi, c_lo, c_hi] (6 limbs = 3 words)
    /// Outputs: [maj_lo, maj_hi] (2 limbs = 1 word)
    pub fn generate_witness_full(&self, inputs: &[u64]) -> Result<MajWitness, String> {
        if inputs.len() != 6 {
            return Err(format!("Expected 6 inputs, got {}", inputs.len()));
        }

        let a_lo = inputs[0];
        let a_hi = inputs[1];
        let b_lo = inputs[2];
        let b_hi = inputs[3];
        let c_lo = inputs[4];
        let c_hi = inputs[5];

        // Step 1: a AND b
        let and1 = And16::new();
        let w_and1_lo = and1.generate_witness(&[a_lo, b_lo])?;
        let a_and_b_lo = w_and1_lo[2];
        let w_and1_hi = and1.generate_witness(&[a_hi, b_hi])?;
        let a_and_b_hi = w_and1_hi[2];

        // Step 2: a AND c
        let and2 = And16::new();
        let w_and2_lo = and2.generate_witness(&[a_lo, c_lo])?;
        let a_and_c_lo = w_and2_lo[2];
        let w_and2_hi = and2.generate_witness(&[a_hi, c_hi])?;
        let a_and_c_hi = w_and2_hi[2];

        // Step 3: b AND c
        let and3 = And16::new();
        let w_and3_lo = and3.generate_witness(&[b_lo, c_lo])?;
        let b_and_c_lo = w_and3_lo[2];
        let w_and3_hi = and3.generate_witness(&[b_hi, c_hi])?;
        let b_and_c_hi = w_and3_hi[2];

        // Step 4: (a AND b) XOR (a AND c)
        let xor1 = Xor16::new();
        let w_xor1_lo = xor1.generate_witness(&[a_and_b_lo, a_and_c_lo])?;
        let temp_lo = w_xor1_lo[2];
        let w_xor1_hi = xor1.generate_witness(&[a_and_b_hi, a_and_c_hi])?;
        let temp_hi = w_xor1_hi[2];

        // Step 5: temp XOR (b AND c)
        let xor2 = Xor16::new();
        let w_xor2_lo = xor2.generate_witness(&[temp_lo, b_and_c_lo])?;
        let maj_lo = w_xor2_lo[2];
        let w_xor2_hi = xor2.generate_witness(&[temp_hi, b_and_c_hi])?;
        let maj_hi = w_xor2_hi[2];

        Ok(MajWitness {
            // Inputs
            a_lo,
            a_hi,
            b_lo,
            b_hi,
            c_lo,
            c_hi,
            // Outputs
            maj_lo,
            maj_hi,
            // Intermediate values
            a_and_b_lo,
            a_and_b_hi,
            a_and_c_lo,
            a_and_c_hi,
            b_and_c_lo,
            b_and_c_hi,
            temp_lo,
            temp_hi,
        })
    }
}

/// Complete witness for Maj function
#[derive(Debug, Clone)]
pub struct MajWitness {
    // Inputs
    pub a_lo: u64,
    pub a_hi: u64,
    pub b_lo: u64,
    pub b_hi: u64,
    pub c_lo: u64,
    pub c_hi: u64,
    // Outputs
    pub maj_lo: u64,
    pub maj_hi: u64,
    // Intermediate values
    pub a_and_b_lo: u64,
    pub a_and_b_hi: u64,
    pub a_and_c_lo: u64,
    pub a_and_c_hi: u64,
    pub b_and_c_lo: u64,
    pub b_and_c_hi: u64,
    pub temp_lo: u64,
    pub temp_hi: u64,
}

// ============================================================================
// Σ0 (Upper Sigma 0) Function
// ============================================================================

/// Σ0(a) = ROTR2(a) XOR ROTR13(a) XOR ROTR22(a)
///
/// Used in SHA-256 compression function for updating variable 'a'
/// Note: ROTR22 = ROTR16 + ROTR6 (optimized composition)
pub struct Sigma0_2Limb {}

impl Sigma0_2Limb {
    /// Create a new Σ0 function gadget
    pub fn new() -> Self {
        Self {}
    }

    /// Generate witness for Σ0 function
    ///
    /// Inputs: [a_lo, a_hi] (2 limbs = 1 word)
    /// Outputs: [sigma0_lo, sigma0_hi] (2 limbs = 1 word)
    pub fn generate_witness_full(&self, inputs: &[u64]) -> Result<Sigma0Witness, String> {
        if inputs.len() != 2 {
            return Err(format!("Expected 2 inputs, got {}", inputs.len()));
        }

        let a_lo = inputs[0];
        let a_hi = inputs[1];

        // Step 1: ROTR2(a)
        let rotr2 = Rotr2Limb::new(2)?;
        let w_rotr2 = rotr2.generate_witness(&[a_lo, a_hi])?;
        let rotr2_lo = w_rotr2[2];
        let rotr2_hi = w_rotr2[3];

        // Step 2: ROTR13(a)
        let rotr13 = Rotr2Limb::new(13)?;
        let w_rotr13 = rotr13.generate_witness(&[a_lo, a_hi])?;
        let rotr13_lo = w_rotr13[2];
        let rotr13_hi = w_rotr13[3];

        // Step 3: ROTR22(a) = ROTR16(a) + ROTR6
        let rotr16 = Rotr2Limb::new(16)?;
        let w_rotr16 = rotr16.generate_witness(&[a_lo, a_hi])?;
        let rotr16_lo = w_rotr16[2];
        let rotr16_hi = w_rotr16[3];

        let rotr6 = Rotr2Limb::new(6)?;
        let w_rotr6 = rotr6.generate_witness(&[rotr16_lo, rotr16_hi])?;
        let rotr22_lo = w_rotr6[2];
        let rotr22_hi = w_rotr6[3];

        // Step 4: ROTR2 XOR ROTR13
        let xor1 = Xor16::new();
        let w_xor1_lo = xor1.generate_witness(&[rotr2_lo, rotr13_lo])?;
        let temp_lo = w_xor1_lo[2];
        let w_xor1_hi = xor1.generate_witness(&[rotr2_hi, rotr13_hi])?;
        let temp_hi = w_xor1_hi[2];

        // Step 5: temp XOR ROTR22
        let xor2 = Xor16::new();
        let w_xor2_lo = xor2.generate_witness(&[temp_lo, rotr22_lo])?;
        let sigma0_lo = w_xor2_lo[2];
        let w_xor2_hi = xor2.generate_witness(&[temp_hi, rotr22_hi])?;
        let sigma0_hi = w_xor2_hi[2];

        Ok(Sigma0Witness {
            a_lo,
            a_hi,
            sigma0_lo,
            sigma0_hi,
            rotr2_lo,
            rotr2_hi,
            rotr13_lo,
            rotr13_hi,
            rotr16_lo,
            rotr16_hi,
            rotr22_lo,
            rotr22_hi,
            temp_lo,
            temp_hi,
        })
    }
}

/// Complete witness for Σ0 function
#[derive(Debug, Clone)]
pub struct Sigma0Witness {
    pub a_lo: u64,
    pub a_hi: u64,
    pub sigma0_lo: u64,
    pub sigma0_hi: u64,
    pub rotr2_lo: u64,
    pub rotr2_hi: u64,
    pub rotr13_lo: u64,
    pub rotr13_hi: u64,
    pub rotr16_lo: u64,
    pub rotr16_hi: u64,
    pub rotr22_lo: u64,
    pub rotr22_hi: u64,
    pub temp_lo: u64,
    pub temp_hi: u64,
}

// ============================================================================
// Σ1 (Upper Sigma 1) Function
// ============================================================================

/// Σ1(e) = ROTR6(e) XOR ROTR11(e) XOR ROTR25(e)
///
/// Used in SHA-256 compression function for computing T1
/// Note: ROTR25 = ROTR16 + ROTR9 (optimized composition)
pub struct Sigma1_2Limb {}

impl Sigma1_2Limb {
    /// Create a new Σ1 function gadget
    pub fn new() -> Self {
        Self {}
    }

    /// Generate witness for Σ1 function
    ///
    /// Inputs: [e_lo, e_hi] (2 limbs = 1 word)
    /// Outputs: [sigma1_lo, sigma1_hi] (2 limbs = 1 word)
    pub fn generate_witness_full(&self, inputs: &[u64]) -> Result<Sigma1Witness, String> {
        if inputs.len() != 2 {
            return Err(format!("Expected 2 inputs, got {}", inputs.len()));
        }

        let e_lo = inputs[0];
        let e_hi = inputs[1];

        // Step 1: ROTR6(e)
        let rotr6 = Rotr2Limb::new(6)?;
        let w_rotr6 = rotr6.generate_witness(&[e_lo, e_hi])?;
        let rotr6_lo = w_rotr6[2];
        let rotr6_hi = w_rotr6[3];

        // Step 2: ROTR11(e)
        let rotr11 = Rotr2Limb::new(11)?;
        let w_rotr11 = rotr11.generate_witness(&[e_lo, e_hi])?;
        let rotr11_lo = w_rotr11[2];
        let rotr11_hi = w_rotr11[3];

        // Step 3: ROTR25(e) = ROTR16(e) + ROTR9
        let rotr16 = Rotr2Limb::new(16)?;
        let w_rotr16 = rotr16.generate_witness(&[e_lo, e_hi])?;
        let rotr16_lo = w_rotr16[2];
        let rotr16_hi = w_rotr16[3];

        let rotr9 = Rotr2Limb::new(9)?;
        let w_rotr9 = rotr9.generate_witness(&[rotr16_lo, rotr16_hi])?;
        let rotr25_lo = w_rotr9[2];
        let rotr25_hi = w_rotr9[3];

        // Step 4: ROTR6 XOR ROTR11
        let xor1 = Xor16::new();
        let w_xor1_lo = xor1.generate_witness(&[rotr6_lo, rotr11_lo])?;
        let temp_lo = w_xor1_lo[2];
        let w_xor1_hi = xor1.generate_witness(&[rotr6_hi, rotr11_hi])?;
        let temp_hi = w_xor1_hi[2];

        // Step 5: temp XOR ROTR25
        let xor2 = Xor16::new();
        let w_xor2_lo = xor2.generate_witness(&[temp_lo, rotr25_lo])?;
        let sigma1_lo = w_xor2_lo[2];
        let w_xor2_hi = xor2.generate_witness(&[temp_hi, rotr25_hi])?;
        let sigma1_hi = w_xor2_hi[2];

        Ok(Sigma1Witness {
            e_lo,
            e_hi,
            sigma1_lo,
            sigma1_hi,
            rotr6_lo,
            rotr6_hi,
            rotr11_lo,
            rotr11_hi,
            rotr16_lo,
            rotr16_hi,
            rotr25_lo,
            rotr25_hi,
            temp_lo,
            temp_hi,
        })
    }
}

/// Complete witness for Σ1 function
#[derive(Debug, Clone)]
pub struct Sigma1Witness {
    pub e_lo: u64,
    pub e_hi: u64,
    pub sigma1_lo: u64,
    pub sigma1_hi: u64,
    pub rotr6_lo: u64,
    pub rotr6_hi: u64,
    pub rotr11_lo: u64,
    pub rotr11_hi: u64,
    pub rotr16_lo: u64,
    pub rotr16_hi: u64,
    pub rotr25_lo: u64,
    pub rotr25_hi: u64,
    pub temp_lo: u64,
    pub temp_hi: u64,
}

// ============================================================================
// σ0 (Lower Sigma 0) Function - Message Schedule
// ============================================================================

/// σ0(x) = ROTR7(x) XOR ROTR18(x) XOR SHR3(x)
///
/// Used in SHA-256 message schedule expansion
/// Note: ROTR18 = ROTR16 + ROTR2 (optimized composition)
pub struct Sigma0Lower_2Limb {}

impl Sigma0Lower_2Limb {
    /// Create a new σ0 function gadget
    pub fn new() -> Self {
        Self {}
    }

    /// Generate witness for σ0 function
    ///
    /// Inputs: [x_lo, x_hi] (2 limbs = 1 word)
    /// Outputs: [sigma0_lo, sigma0_hi] (2 limbs = 1 word)
    pub fn generate_witness_full(&self, inputs: &[u64]) -> Result<Sigma0LowerWitness, String> {
        if inputs.len() != 2 {
            return Err(format!("Expected 2 inputs, got {}", inputs.len()));
        }

        let x_lo = inputs[0];
        let x_hi = inputs[1];

        // Step 1: ROTR7(x)
        let rotr7 = Rotr2Limb::new(7)?;
        let w_rotr7 = rotr7.generate_witness(&[x_lo, x_hi])?;
        let rotr7_lo = w_rotr7[2];
        let rotr7_hi = w_rotr7[3];

        // Step 2: ROTR18(x) = ROTR16(x) + ROTR2
        let rotr16 = Rotr2Limb::new(16)?;
        let w_rotr16 = rotr16.generate_witness(&[x_lo, x_hi])?;
        let rotr16_lo = w_rotr16[2];
        let rotr16_hi = w_rotr16[3];

        let rotr2 = Rotr2Limb::new(2)?;
        let w_rotr2 = rotr2.generate_witness(&[rotr16_lo, rotr16_hi])?;
        let rotr18_lo = w_rotr2[2];
        let rotr18_hi = w_rotr2[3];

        // Step 3: SHR3(x)
        let shr3 = Shr2Limb::new(3)?;
        let w_shr3 = shr3.generate_witness(&[x_lo, x_hi])?;
        let shr3_lo = w_shr3[2];
        let shr3_hi = w_shr3[3];

        // Step 4: ROTR7 XOR ROTR18
        let xor1 = Xor16::new();
        let w_xor1_lo = xor1.generate_witness(&[rotr7_lo, rotr18_lo])?;
        let temp_lo = w_xor1_lo[2];
        let w_xor1_hi = xor1.generate_witness(&[rotr7_hi, rotr18_hi])?;
        let temp_hi = w_xor1_hi[2];

        // Step 5: temp XOR SHR3
        let xor2 = Xor16::new();
        let w_xor2_lo = xor2.generate_witness(&[temp_lo, shr3_lo])?;
        let sigma0_lower_lo = w_xor2_lo[2];
        let w_xor2_hi = xor2.generate_witness(&[temp_hi, shr3_hi])?;
        let sigma0_lower_hi = w_xor2_hi[2];

        Ok(Sigma0LowerWitness {
            x_lo,
            x_hi,
            sigma0_lower_lo,
            sigma0_lower_hi,
            rotr7_lo,
            rotr7_hi,
            rotr16_lo,
            rotr16_hi,
            rotr18_lo,
            rotr18_hi,
            shr3_lo,
            shr3_hi,
            temp_lo,
            temp_hi,
        })
    }
}

/// Complete witness for σ0 function
#[derive(Debug, Clone)]
pub struct Sigma0LowerWitness {
    pub x_lo: u64,
    pub x_hi: u64,
    pub sigma0_lower_lo: u64,
    pub sigma0_lower_hi: u64,
    pub rotr7_lo: u64,
    pub rotr7_hi: u64,
    pub rotr16_lo: u64,
    pub rotr16_hi: u64,
    pub rotr18_lo: u64,
    pub rotr18_hi: u64,
    pub shr3_lo: u64,
    pub shr3_hi: u64,
    pub temp_lo: u64,
    pub temp_hi: u64,
}

// ============================================================================
// σ1 (Lower Sigma 1) Function - Message Schedule
// ============================================================================

/// σ1(x) = ROTR17(x) XOR ROTR19(x) XOR SHR10(x)
///
/// Used in SHA-256 message schedule expansion
/// Note: ROTR17 = ROTR16 + ROTR1, ROTR19 = ROTR16 + ROTR3
pub struct Sigma1Lower_2Limb {}

impl Sigma1Lower_2Limb {
    /// Create a new σ1 function gadget
    pub fn new() -> Self {
        Self {}
    }

    /// Generate witness for σ1 function
    ///
    /// Inputs: [x_lo, x_hi] (2 limbs = 1 word)
    /// Outputs: [sigma1_lo, sigma1_hi] (2 limbs = 1 word)
    pub fn generate_witness_full(&self, inputs: &[u64]) -> Result<Sigma1LowerWitness, String> {
        if inputs.len() != 2 {
            return Err(format!("Expected 2 inputs, got {}", inputs.len()));
        }

        let x_lo = inputs[0];
        let x_hi = inputs[1];

        // Step 1: ROTR17(x) = ROTR16(x) + ROTR1
        let rotr16 = Rotr2Limb::new(16)?;
        let w_rotr16 = rotr16.generate_witness(&[x_lo, x_hi])?;
        let rotr16_lo = w_rotr16[2];
        let rotr16_hi = w_rotr16[3];

        let rotr1 = Rotr2Limb::new(1)?;
        let w_rotr1 = rotr1.generate_witness(&[rotr16_lo, rotr16_hi])?;
        let rotr17_lo = w_rotr1[2];
        let rotr17_hi = w_rotr1[3];

        // Step 2: ROTR19(x) = ROTR16(x) + ROTR3
        let rotr3 = Rotr2Limb::new(3)?;
        let w_rotr3 = rotr3.generate_witness(&[rotr16_lo, rotr16_hi])?;
        let rotr19_lo = w_rotr3[2];
        let rotr19_hi = w_rotr3[3];

        // Step 3: SHR10(x)
        let shr10 = Shr2Limb::new(10)?;
        let w_shr10 = shr10.generate_witness(&[x_lo, x_hi])?;
        let shr10_lo = w_shr10[2];
        let shr10_hi = w_shr10[3];

        // Step 4: ROTR17 XOR ROTR19
        let xor1 = Xor16::new();
        let w_xor1_lo = xor1.generate_witness(&[rotr17_lo, rotr19_lo])?;
        let temp_lo = w_xor1_lo[2];
        let w_xor1_hi = xor1.generate_witness(&[rotr17_hi, rotr19_hi])?;
        let temp_hi = w_xor1_hi[2];

        // Step 5: temp XOR SHR10
        let xor2 = Xor16::new();
        let w_xor2_lo = xor2.generate_witness(&[temp_lo, shr10_lo])?;
        let sigma1_lower_lo = w_xor2_lo[2];
        let w_xor2_hi = xor2.generate_witness(&[temp_hi, shr10_hi])?;
        let sigma1_lower_hi = w_xor2_hi[2];

        Ok(Sigma1LowerWitness {
            x_lo,
            x_hi,
            sigma1_lower_lo,
            sigma1_lower_hi,
            rotr16_lo,
            rotr16_hi,
            rotr17_lo,
            rotr17_hi,
            rotr19_lo,
            rotr19_hi,
            shr10_lo,
            shr10_hi,
            temp_lo,
            temp_hi,
        })
    }
}

/// Complete witness for σ1 function
#[derive(Debug, Clone)]
pub struct Sigma1LowerWitness {
    pub x_lo: u64,
    pub x_hi: u64,
    pub sigma1_lower_lo: u64,
    pub sigma1_lower_hi: u64,
    pub rotr16_lo: u64,
    pub rotr16_hi: u64,
    pub rotr17_lo: u64,
    pub rotr17_hi: u64,
    pub rotr19_lo: u64,
    pub rotr19_hi: u64,
    pub shr10_lo: u64,
    pub shr10_hi: u64,
    pub temp_lo: u64,
    pub temp_hi: u64,
}

// ============================================================================
// SHA-256 Round Function
// ============================================================================

/// SHA-256 Round Function: Computes one round of compression
///
/// Round computation:
/// - T1 = h + Σ1(e) + Ch(e,f,g) + K[t] + W[t]
/// - T2 = Σ0(a) + Maj(a,b,c)
/// - New state: (T1+T2, a, b, c, d+T1, e, f, g)
///
/// This is the core of the SHA-256 compression function, executed 64 times.
pub struct Sha256Round {}

impl Sha256Round {
    /// Create a new SHA-256 round function gadget
    pub fn new() -> Self {
        Self {}
    }

    /// Generate witness for one SHA-256 round
    ///
    /// Inputs: [a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, d_lo, d_hi,
    ///          e_lo, e_hi, f_lo, f_hi, g_lo, g_hi, h_lo, h_hi,
    ///          k_lo, k_hi, w_lo, w_hi]
    /// (20 limbs = 10 words: 8-word state + round constant + message word)
    ///
    /// Outputs: New 8-word state after round
    pub fn generate_witness_full(&self, inputs: &[u64]) -> Result<RoundWitness, String> {
        if inputs.len() != 20 {
            return Err(format!("Expected 20 inputs, got {}", inputs.len()));
        }

        // Extract inputs
        let a_lo = inputs[0];
        let a_hi = inputs[1];
        let b_lo = inputs[2];
        let b_hi = inputs[3];
        let c_lo = inputs[4];
        let c_hi = inputs[5];
        let d_lo = inputs[6];
        let d_hi = inputs[7];
        let e_lo = inputs[8];
        let e_hi = inputs[9];
        let f_lo = inputs[10];
        let f_hi = inputs[11];
        let g_lo = inputs[12];
        let g_hi = inputs[13];
        let h_lo = inputs[14];
        let h_hi = inputs[15];
        let k_lo = inputs[16];
        let k_hi = inputs[17];
        let w_lo = inputs[18];
        let w_hi = inputs[19];

        // Step 1: Compute Σ1(e)
        let sigma1 = Sigma1_2Limb::new();
        let sigma1_witness = sigma1.generate_witness_full(&[e_lo, e_hi])?;
        let sigma1_e_lo = sigma1_witness.sigma1_lo;
        let sigma1_e_hi = sigma1_witness.sigma1_hi;

        // Step 2: Compute Ch(e, f, g)
        let ch = Ch2Limb::new();
        let ch_witness = ch.generate_witness_full(&[e_lo, e_hi, f_lo, f_hi, g_lo, g_hi])?;
        let ch_efg_lo = ch_witness.ch_lo;
        let ch_efg_hi = ch_witness.ch_hi;

        // Step 3: Compute T1 = h + Σ1(e) + Ch(e,f,g) + K[t] + W[t]
        // Note: We need to track carries for addition in M31 field
        // For now, we compute in u32 space and decompose (witness generation)
        let h_32 = ((h_hi as u32) << 16) | (h_lo as u32);
        let sigma1_e_32 = ((sigma1_e_hi as u32) << 16) | (sigma1_e_lo as u32);
        let ch_efg_32 = ((ch_efg_hi as u32) << 16) | (ch_efg_lo as u32);
        let k_32 = ((k_hi as u32) << 16) | (k_lo as u32);
        let w_32 = ((w_hi as u32) << 16) | (w_lo as u32);

        let t1_32 = h_32
            .wrapping_add(sigma1_e_32)
            .wrapping_add(ch_efg_32)
            .wrapping_add(k_32)
            .wrapping_add(w_32);

        let t1_lo = (t1_32 & 0xFFFF) as u64;
        let t1_hi = (t1_32 >> 16) as u64;

        // Step 4: Compute Σ0(a)
        let sigma0 = Sigma0_2Limb::new();
        let sigma0_witness = sigma0.generate_witness_full(&[a_lo, a_hi])?;
        let sigma0_a_lo = sigma0_witness.sigma0_lo;
        let sigma0_a_hi = sigma0_witness.sigma0_hi;

        // Step 5: Compute Maj(a, b, c)
        let maj = Maj2Limb::new();
        let maj_witness = maj.generate_witness_full(&[a_lo, a_hi, b_lo, b_hi, c_lo, c_hi])?;
        let maj_abc_lo = maj_witness.maj_lo;
        let maj_abc_hi = maj_witness.maj_hi;

        // Step 6: Compute T2 = Σ0(a) + Maj(a,b,c)
        let sigma0_a_32 = ((sigma0_a_hi as u32) << 16) | (sigma0_a_lo as u32);
        let maj_abc_32 = ((maj_abc_hi as u32) << 16) | (maj_abc_lo as u32);

        let t2_32 = sigma0_a_32.wrapping_add(maj_abc_32);
        let t2_lo = (t2_32 & 0xFFFF) as u64;
        let t2_hi = (t2_32 >> 16) as u64;

        // Step 7: Compute new state
        // new_a = T1 + T2
        let new_a_32 = t1_32.wrapping_add(t2_32);
        let new_a_lo = (new_a_32 & 0xFFFF) as u64;
        let new_a_hi = (new_a_32 >> 16) as u64;

        // new_b = old_a
        let new_b_lo = a_lo;
        let new_b_hi = a_hi;

        // new_c = old_b
        let new_c_lo = b_lo;
        let new_c_hi = b_hi;

        // new_d = old_c
        let new_d_lo = c_lo;
        let new_d_hi = c_hi;

        // new_e = d + T1
        let d_32 = ((d_hi as u32) << 16) | (d_lo as u32);
        let new_e_32 = d_32.wrapping_add(t1_32);
        let new_e_lo = (new_e_32 & 0xFFFF) as u64;
        let new_e_hi = (new_e_32 >> 16) as u64;

        // new_f = old_e
        let new_f_lo = e_lo;
        let new_f_hi = e_hi;

        // new_g = old_f
        let new_g_lo = f_lo;
        let new_g_hi = f_hi;

        // new_h = old_g
        let new_h_lo = g_lo;
        let new_h_hi = g_hi;

        Ok(RoundWitness {
            // Input state
            a_lo,
            a_hi,
            b_lo,
            b_hi,
            c_lo,
            c_hi,
            d_lo,
            d_hi,
            e_lo,
            e_hi,
            f_lo,
            f_hi,
            g_lo,
            g_hi,
            h_lo,
            h_hi,
            k_lo,
            k_hi,
            w_lo,
            w_hi,
            // Intermediate computations
            sigma1_e_lo,
            sigma1_e_hi,
            ch_efg_lo,
            ch_efg_hi,
            t1_lo,
            t1_hi,
            sigma0_a_lo,
            sigma0_a_hi,
            maj_abc_lo,
            maj_abc_hi,
            t2_lo,
            t2_hi,
            // Output state
            new_a_lo,
            new_a_hi,
            new_b_lo,
            new_b_hi,
            new_c_lo,
            new_c_hi,
            new_d_lo,
            new_d_hi,
            new_e_lo,
            new_e_hi,
            new_f_lo,
            new_f_hi,
            new_g_lo,
            new_g_hi,
            new_h_lo,
            new_h_hi,
        })
    }
}

/// Complete witness for one SHA-256 round
#[derive(Debug, Clone)]
pub struct RoundWitness {
    // Input state (8 words = 16 limbs)
    pub a_lo: u64,
    pub a_hi: u64,
    pub b_lo: u64,
    pub b_hi: u64,
    pub c_lo: u64,
    pub c_hi: u64,
    pub d_lo: u64,
    pub d_hi: u64,
    pub e_lo: u64,
    pub e_hi: u64,
    pub f_lo: u64,
    pub f_hi: u64,
    pub g_lo: u64,
    pub g_hi: u64,
    pub h_lo: u64,
    pub h_hi: u64,

    // Round inputs (2 words = 4 limbs)
    pub k_lo: u64,
    pub k_hi: u64,
    pub w_lo: u64,
    pub w_hi: u64,

    // Intermediate T1 components
    pub sigma1_e_lo: u64,
    pub sigma1_e_hi: u64,
    pub ch_efg_lo: u64,
    pub ch_efg_hi: u64,
    pub t1_lo: u64,
    pub t1_hi: u64,

    // Intermediate T2 components
    pub sigma0_a_lo: u64,
    pub sigma0_a_hi: u64,
    pub maj_abc_lo: u64,
    pub maj_abc_hi: u64,
    pub t2_lo: u64,
    pub t2_hi: u64,

    // Output state (8 words = 16 limbs)
    pub new_a_lo: u64,
    pub new_a_hi: u64,
    pub new_b_lo: u64,
    pub new_b_hi: u64,
    pub new_c_lo: u64,
    pub new_c_hi: u64,
    pub new_d_lo: u64,
    pub new_d_hi: u64,
    pub new_e_lo: u64,
    pub new_e_hi: u64,
    pub new_f_lo: u64,
    pub new_f_hi: u64,
    pub new_g_lo: u64,
    pub new_g_hi: u64,
    pub new_h_lo: u64,
    pub new_h_hi: u64,
}

// ============================================================================
// Message Schedule Expansion
// ============================================================================

/// SHA-256 Message Schedule: Expands 16 message words to 64 words
///
/// W[t] = σ1(W[t-2]) + W[t-7] + σ0(W[t-15]) + W[t-16]  for t >= 16
///
/// This generates witness for one message schedule word expansion.
pub struct MessageScheduleWord {}

impl MessageScheduleWord {
    /// Create a new message schedule word gadget
    pub fn new() -> Self {
        Self {}
    }

    /// Generate witness for one message schedule word W[t]
    ///
    /// Inputs: [w_t_minus_2_lo, w_t_minus_2_hi,
    ///          w_t_minus_7_lo, w_t_minus_7_hi,
    ///          w_t_minus_15_lo, w_t_minus_15_hi,
    ///          w_t_minus_16_lo, w_t_minus_16_hi]
    /// (8 limbs = 4 words: W[t-2], W[t-7], W[t-15], W[t-16])
    ///
    /// Output: W[t] = σ1(W[t-2]) + W[t-7] + σ0(W[t-15]) + W[t-16]
    pub fn generate_witness_full(
        &self,
        inputs: &[u64],
    ) -> Result<MessageScheduleWitness, String> {
        if inputs.len() != 8 {
            return Err(format!("Expected 8 inputs, got {}", inputs.len()));
        }

        let w_t_minus_2_lo = inputs[0];
        let w_t_minus_2_hi = inputs[1];
        let w_t_minus_7_lo = inputs[2];
        let w_t_minus_7_hi = inputs[3];
        let w_t_minus_15_lo = inputs[4];
        let w_t_minus_15_hi = inputs[5];
        let w_t_minus_16_lo = inputs[6];
        let w_t_minus_16_hi = inputs[7];

        // Step 1: Compute σ1(W[t-2])
        let sigma1_lower = Sigma1Lower_2Limb::new();
        let sigma1_witness = sigma1_lower.generate_witness_full(&[w_t_minus_2_lo, w_t_minus_2_hi])?;
        let sigma1_w2_lo = sigma1_witness.sigma1_lower_lo;
        let sigma1_w2_hi = sigma1_witness.sigma1_lower_hi;

        // Step 2: Compute σ0(W[t-15])
        let sigma0_lower = Sigma0Lower_2Limb::new();
        let sigma0_witness =
            sigma0_lower.generate_witness_full(&[w_t_minus_15_lo, w_t_minus_15_hi])?;
        let sigma0_w15_lo = sigma0_witness.sigma0_lower_lo;
        let sigma0_w15_hi = sigma0_witness.sigma0_lower_hi;

        // Step 3: Compute W[t] = σ1(W[t-2]) + W[t-7] + σ0(W[t-15]) + W[t-16]
        // Convert to u32 for addition (witness generation)
        let sigma1_w2_32 = ((sigma1_w2_hi as u32) << 16) | (sigma1_w2_lo as u32);
        let w_t_minus_7_32 = ((w_t_minus_7_hi as u32) << 16) | (w_t_minus_7_lo as u32);
        let sigma0_w15_32 = ((sigma0_w15_hi as u32) << 16) | (sigma0_w15_lo as u32);
        let w_t_minus_16_32 = ((w_t_minus_16_hi as u32) << 16) | (w_t_minus_16_lo as u32);

        let w_t_32 = sigma1_w2_32
            .wrapping_add(w_t_minus_7_32)
            .wrapping_add(sigma0_w15_32)
            .wrapping_add(w_t_minus_16_32);

        let w_t_lo = (w_t_32 & 0xFFFF) as u64;
        let w_t_hi = (w_t_32 >> 16) as u64;

        Ok(MessageScheduleWitness {
            w_t_minus_2_lo,
            w_t_minus_2_hi,
            w_t_minus_7_lo,
            w_t_minus_7_hi,
            w_t_minus_15_lo,
            w_t_minus_15_hi,
            w_t_minus_16_lo,
            w_t_minus_16_hi,
            sigma1_w2_lo,
            sigma1_w2_hi,
            sigma0_w15_lo,
            sigma0_w15_hi,
            w_t_lo,
            w_t_hi,
        })
    }
}

/// Complete witness for one message schedule word expansion
#[derive(Debug, Clone)]
pub struct MessageScheduleWitness {
    // Input words
    pub w_t_minus_2_lo: u64,
    pub w_t_minus_2_hi: u64,
    pub w_t_minus_7_lo: u64,
    pub w_t_minus_7_hi: u64,
    pub w_t_minus_15_lo: u64,
    pub w_t_minus_15_hi: u64,
    pub w_t_minus_16_lo: u64,
    pub w_t_minus_16_hi: u64,

    // Intermediate computations
    pub sigma1_w2_lo: u64,
    pub sigma1_w2_hi: u64,
    pub sigma0_w15_lo: u64,
    pub sigma0_w15_hi: u64,

    // Output word W[t]
    pub w_t_lo: u64,
    pub w_t_hi: u64,
}

// ============================================================================
// SHA-256 Round Constants
// ============================================================================

/// SHA-256 round constants K[0..63]
/// These are the first 32 bits of the fractional parts of the cube roots
/// of the first 64 primes (2, 3, 5, 7, 11, ..., 311)
pub const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// SHA-256 initial hash values H[0..7]
/// These are the first 32 bits of the fractional parts of the square roots
/// of the first 8 primes (2, 3, 5, 7, 11, 13, 17, 19)
pub const H0: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

// ============================================================================
// Full SHA-256 Hash Computation
// ============================================================================

/// SHA-256 Full Hash: Complete witness generation for SHA-256
///
/// Takes a message of arbitrary length, pads it, and computes the full
/// SHA-256 hash using the round function and message schedule.
pub struct Sha256Hash2Limb {}

impl Sha256Hash2Limb {
    /// Create a new SHA-256 hash witness generator
    pub fn new() -> Self {
        Self {}
    }

    /// Pad message according to SHA-256 specification
    ///
    /// Padding format:
    /// - Append bit '1' (as byte 0x80)
    /// - Append zeros until length ≡ 448 (mod 512)
    /// - Append 64-bit message length (in bits) as big-endian
    fn pad_message(message: &[u8]) -> Vec<u8> {
        let msg_len_bits = (message.len() as u64) * 8;
        let mut padded = message.to_vec();

        // Append 0x80 (bit '1' followed by zeros)
        padded.push(0x80);

        // Calculate padding length to reach 448 bits (56 bytes) mod 512
        let current_len = padded.len();
        let block_size = 64; // 512 bits = 64 bytes
        let target_len = ((current_len + block_size - 1) / block_size) * block_size;
        let padding_len = if (current_len % block_size) <= 56 {
            56 - (current_len % block_size)
        } else {
            block_size + 56 - (current_len % block_size)
        };

        // Append zeros
        padded.resize(current_len + padding_len, 0);

        // Append 64-bit message length (big-endian)
        padded.extend_from_slice(&msg_len_bits.to_be_bytes());

        padded
    }

    /// Convert 4 bytes to a 32-bit word (big-endian)
    fn bytes_to_word(bytes: &[u8]) -> u32 {
        ((bytes[0] as u32) << 24)
            | ((bytes[1] as u32) << 16)
            | ((bytes[2] as u32) << 8)
            | (bytes[3] as u32)
    }

    /// Generate witness for full SHA-256 hash
    ///
    /// Input: message bytes
    /// Output: Complete witness including all rounds and message schedule
    pub fn generate_witness_full(
        &self,
        message: &[u8],
    ) -> Result<Sha256HashWitness, String> {
        // Step 1: Pad message
        let padded = Self::pad_message(message);

        // Step 2: Process each 512-bit block
        let num_blocks = padded.len() / 64;
        let mut h = H0; // Initialize working variables

        let round_fn = Sha256Round::new();
        let msg_sched = MessageScheduleWord::new();

        let mut all_round_witnesses = Vec::new();
        let mut all_message_schedules = Vec::new();

        for block_idx in 0..num_blocks {
            let block_start = block_idx * 64;
            let block = &padded[block_start..block_start + 64];

            // Parse block into 16 words W[0..15]
            let mut w = [0u32; 64];
            for t in 0..16 {
                w[t] = Self::bytes_to_word(&block[t * 4..(t + 1) * 4]);
            }

            // Expand message schedule W[16..63]
            for t in 16..64 {
                let inputs = vec![
                    (w[t - 2] & 0xFFFF) as u64,
                    (w[t - 2] >> 16) as u64,
                    (w[t - 7] & 0xFFFF) as u64,
                    (w[t - 7] >> 16) as u64,
                    (w[t - 15] & 0xFFFF) as u64,
                    (w[t - 15] >> 16) as u64,
                    (w[t - 16] & 0xFFFF) as u64,
                    (w[t - 16] >> 16) as u64,
                ];

                let witness = msg_sched.generate_witness_full(&inputs)?;
                w[t] = ((witness.w_t_hi as u32) << 16) | (witness.w_t_lo as u32);
                all_message_schedules.push(witness);
            }

            // Initialize working variables for this block
            let mut state = h;

            // 64 rounds
            for t in 0..64 {
                let inputs = vec![
                    (state[0] & 0xFFFF) as u64,
                    (state[0] >> 16) as u64,
                    (state[1] & 0xFFFF) as u64,
                    (state[1] >> 16) as u64,
                    (state[2] & 0xFFFF) as u64,
                    (state[2] >> 16) as u64,
                    (state[3] & 0xFFFF) as u64,
                    (state[3] >> 16) as u64,
                    (state[4] & 0xFFFF) as u64,
                    (state[4] >> 16) as u64,
                    (state[5] & 0xFFFF) as u64,
                    (state[5] >> 16) as u64,
                    (state[6] & 0xFFFF) as u64,
                    (state[6] >> 16) as u64,
                    (state[7] & 0xFFFF) as u64,
                    (state[7] >> 16) as u64,
                    (K[t] & 0xFFFF) as u64,
                    (K[t] >> 16) as u64,
                    (w[t] & 0xFFFF) as u64,
                    (w[t] >> 16) as u64,
                ];

                let round_witness = round_fn.generate_witness_full(&inputs)?;

                // Update state from round witness
                state[0] = ((round_witness.new_a_hi as u32) << 16) | (round_witness.new_a_lo as u32);
                state[1] = ((round_witness.new_b_hi as u32) << 16) | (round_witness.new_b_lo as u32);
                state[2] = ((round_witness.new_c_hi as u32) << 16) | (round_witness.new_c_lo as u32);
                state[3] = ((round_witness.new_d_hi as u32) << 16) | (round_witness.new_d_lo as u32);
                state[4] = ((round_witness.new_e_hi as u32) << 16) | (round_witness.new_e_lo as u32);
                state[5] = ((round_witness.new_f_hi as u32) << 16) | (round_witness.new_f_lo as u32);
                state[6] = ((round_witness.new_g_hi as u32) << 16) | (round_witness.new_g_lo as u32);
                state[7] = ((round_witness.new_h_hi as u32) << 16) | (round_witness.new_h_lo as u32);

                all_round_witnesses.push(round_witness);
            }

            // Add compressed block to hash (final addition)
            for i in 0..8 {
                h[i] = h[i].wrapping_add(state[i]);
            }
        }

        // Convert final hash to limbs
        let hash_limbs: Vec<u64> = h
            .iter()
            .flat_map(|&word| vec![(word & 0xFFFF) as u64, (word >> 16) as u64])
            .collect();

        Ok(Sha256HashWitness {
            message: message.to_vec(),
            padded_message: padded,
            num_blocks,
            round_witnesses: all_round_witnesses,
            message_schedule_witnesses: all_message_schedules,
            final_hash_limbs: hash_limbs.try_into().unwrap(),
            final_hash: h,
        })
    }

    /// Compute SHA-256 hash (convenience wrapper that extracts just the hash)
    pub fn hash(&self, message: &[u8]) -> Result<[u8; 32], String> {
        let witness = self.generate_witness_full(message)?;
        let mut hash = [0u8; 32];
        for (i, &word) in witness.final_hash.iter().enumerate() {
            hash[i * 4..(i + 1) * 4].copy_from_slice(&word.to_be_bytes());
        }
        Ok(hash)
    }
}

/// Complete witness for full SHA-256 hash computation
#[derive(Debug, Clone)]
pub struct Sha256HashWitness {
    // Input
    pub message: Vec<u8>,
    pub padded_message: Vec<u8>,
    pub num_blocks: usize,

    // All round witnesses (64 per block)
    pub round_witnesses: Vec<RoundWitness>,

    // All message schedule witnesses (48 per block, for W[16..63])
    pub message_schedule_witnesses: Vec<MessageScheduleWitness>,

    // Final hash (as limbs and as words)
    pub final_hash_limbs: [u64; 16], // 8 words × 2 limbs each
    pub final_hash: [u32; 8],
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_ch_basic() {
        let ch = Ch2Limb::new();

        // Ch(e=0xF0F0, f=0xAAAA, g=0x5555)
        let e = 0xF0F0_u64;
        let f = 0xAAAA_u64;
        let g = 0x5555_u64;

        let witness = ch.generate_witness_full(&[e, 0, f, 0, g, 0]).unwrap();

        // Verify against reference: (e & f) ^ (!e & g)
        let expected = (e & f) ^ ((!e & 0xFFFF) & g);
        assert_eq!(witness.ch_lo, expected);
        assert_eq!(witness.ch_hi, 0);
    }

    #[test]
    fn test_ch_sha256_values() {
        let ch = Ch2Limb::new();

        // Test on SHA-256 initial values
        let e = 0x510E527F_u32;
        let f = 0x9B05688C_u32;
        let g = 0x1F83D9AB_u32;

        let e_lo = (e & 0xFFFF) as u64;
        let e_hi = (e >> 16) as u64;
        let f_lo = (f & 0xFFFF) as u64;
        let f_hi = (f >> 16) as u64;
        let g_lo = (g & 0xFFFF) as u64;
        let g_hi = (g >> 16) as u64;

        let witness = ch
            .generate_witness_full(&[e_lo, e_hi, f_lo, f_hi, g_lo, g_hi])
            .unwrap();

        // Reconstruct and verify
        let result = (witness.ch_lo as u32) | ((witness.ch_hi as u32) << 16);
        let expected = (e & f) ^ (!e & g);
        assert_eq!(result, expected);
    }

    #[test]
    fn test_maj_basic() {
        let maj = Maj2Limb::new();

        let a = 0xFF00_u64;
        let b = 0xF0F0_u64;
        let c = 0xAAAA_u64;

        let witness = maj.generate_witness_full(&[a, 0, b, 0, c, 0]).unwrap();

        // Verify against reference
        let expected = (a & b) ^ (a & c) ^ (b & c);
        assert_eq!(witness.maj_lo, expected);
    }

    #[test]
    fn test_maj_sha256_values() {
        let maj = Maj2Limb::new();

        let a = 0x6A09E667_u32;
        let b = 0xBB67AE85_u32;
        let c = 0x3C6EF372_u32;

        let a_lo = (a & 0xFFFF) as u64;
        let a_hi = (a >> 16) as u64;
        let b_lo = (b & 0xFFFF) as u64;
        let b_hi = (b >> 16) as u64;
        let c_lo = (c & 0xFFFF) as u64;
        let c_hi = (c >> 16) as u64;

        let witness = maj
            .generate_witness_full(&[a_lo, a_hi, b_lo, b_hi, c_lo, c_hi])
            .unwrap();

        let result = (witness.maj_lo as u32) | ((witness.maj_hi as u32) << 16);
        let expected = (a & b) ^ (a & c) ^ (b & c);
        assert_eq!(result, expected);
    }

    #[test]
    fn test_sigma0_basic() {
        let sigma0 = Sigma0_2Limb::new();

        let a = 0x6A09E667_u32;
        let a_lo = (a & 0xFFFF) as u64;
        let a_hi = (a >> 16) as u64;

        let witness = sigma0.generate_witness_full(&[a_lo, a_hi]).unwrap();

        // Verify against reference
        let rotr2 = a.rotate_right(2);
        let rotr13 = a.rotate_right(13);
        let rotr22 = a.rotate_right(22);
        let expected = rotr2 ^ rotr13 ^ rotr22;

        let result = (witness.sigma0_lo as u32) | ((witness.sigma0_hi as u32) << 16);
        assert_eq!(result, expected);
    }

    #[test]
    fn test_sigma0_rotr22_composition() {
        // Verify ROTR22 = ROTR16 + ROTR6
        let sigma0 = Sigma0_2Limb::new();

        let a = 0xABCD1234_u32;
        let a_lo = (a & 0xFFFF) as u64;
        let a_hi = (a >> 16) as u64;

        let witness = sigma0.generate_witness_full(&[a_lo, a_hi]).unwrap();

        // ROTR22 via composition
        let composed = (witness.rotr22_lo as u32) | ((witness.rotr22_hi as u32) << 16);

        // ROTR22 direct
        let direct = a.rotate_right(22);

        assert_eq!(composed, direct);
    }

    #[test]
    fn test_sigma1_basic() {
        let sigma1 = Sigma1_2Limb::new();

        // Test on SHA-256 H[4] initial value
        let e = 0x510E527F_u32;
        let e_lo = (e & 0xFFFF) as u64;
        let e_hi = (e >> 16) as u64;

        let witness = sigma1.generate_witness_full(&[e_lo, e_hi]).unwrap();

        // Verify against reference: Σ1(e) = ROTR6(e) ^ ROTR11(e) ^ ROTR25(e)
        let rotr6 = e.rotate_right(6);
        let rotr11 = e.rotate_right(11);
        let rotr25 = e.rotate_right(25);
        let expected = rotr6 ^ rotr11 ^ rotr25;

        let result = (witness.sigma1_lo as u32) | ((witness.sigma1_hi as u32) << 16);
        assert_eq!(result, expected);
    }

    #[test]
    fn test_sigma1_rotr25_composition() {
        // Verify ROTR25 = ROTR16 + ROTR9
        let sigma1 = Sigma1_2Limb::new();

        let e = 0x9B05688C_u32; // SHA-256 H[5]
        let e_lo = (e & 0xFFFF) as u64;
        let e_hi = (e >> 16) as u64;

        let witness = sigma1.generate_witness_full(&[e_lo, e_hi]).unwrap();

        // ROTR25 via composition (ROTR16 + ROTR9)
        let composed = (witness.rotr25_lo as u32) | ((witness.rotr25_hi as u32) << 16);

        // ROTR25 direct
        let direct = e.rotate_right(25);

        assert_eq!(composed, direct);
    }

    #[test]
    fn test_sigma1_all_sha256_values() {
        // Test Σ1 on all SHA-256 initial hash values
        let sigma1 = Sigma1_2Limb::new();
        let h_values = [
            0x6A09E667_u32, 0xBB67AE85_u32, 0x3C6EF372_u32, 0xA54FF53A_u32,
            0x510E527F_u32, 0x9B05688C_u32, 0x1F83D9AB_u32, 0x5BE0CD19_u32,
        ];

        for &e in &h_values {
            let e_lo = (e & 0xFFFF) as u64;
            let e_hi = (e >> 16) as u64;

            let witness = sigma1.generate_witness_full(&[e_lo, e_hi]).unwrap();
            let result = (witness.sigma1_lo as u32) | ((witness.sigma1_hi as u32) << 16);
            let expected = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);

            assert_eq!(result, expected, "Σ1 failed on 0x{:08X}", e);
        }
    }

    #[test]
    fn test_sigma0_lower_basic() {
        let sigma0_lower = Sigma0Lower_2Limb::new();

        // Test on typical message word
        let x = 0x61626380_u32; // "abc\x80" padding
        let x_lo = (x & 0xFFFF) as u64;
        let x_hi = (x >> 16) as u64;

        let witness = sigma0_lower.generate_witness_full(&[x_lo, x_hi]).unwrap();

        // Verify against reference: σ0(x) = ROTR7(x) ^ ROTR18(x) ^ SHR3(x)
        let rotr7 = x.rotate_right(7);
        let rotr18 = x.rotate_right(18);
        let shr3 = x >> 3;
        let expected = rotr7 ^ rotr18 ^ shr3;

        let result = (witness.sigma0_lower_lo as u32) | ((witness.sigma0_lower_hi as u32) << 16);
        assert_eq!(result, expected);
    }

    #[test]
    fn test_sigma0_lower_rotr18_composition() {
        // Verify ROTR18 = ROTR16 + ROTR2
        let sigma0_lower = Sigma0Lower_2Limb::new();

        let x = 0x12345678_u32;
        let x_lo = (x & 0xFFFF) as u64;
        let x_hi = (x >> 16) as u64;

        let witness = sigma0_lower.generate_witness_full(&[x_lo, x_hi]).unwrap();

        // ROTR18 via composition
        let composed = (witness.rotr18_lo as u32) | ((witness.rotr18_hi as u32) << 16);

        // ROTR18 direct
        let direct = x.rotate_right(18);

        assert_eq!(composed, direct);
    }

    #[test]
    fn test_sigma0_lower_shr3_vs_rotr() {
        // Verify that SHR3 differs from ROTR3 (bits are lost, not wrapped)
        let sigma0_lower = Sigma0Lower_2Limb::new();

        let x = 0x00000007_u32; // Only low 3 bits set
        let x_lo = (x & 0xFFFF) as u64;
        let x_hi = (x >> 16) as u64;

        let witness = sigma0_lower.generate_witness_full(&[x_lo, x_hi]).unwrap();

        // SHR3 should be 0 (bits shifted out)
        let shr3_result = (witness.shr3_lo as u32) | ((witness.shr3_hi as u32) << 16);
        assert_eq!(shr3_result, 0);

        // But ROTR3 would be 0xE0000000 (bits wrapped)
        let rotr3_result = x.rotate_right(3);
        assert_eq!(rotr3_result, 0xE0000000);
        assert_ne!(shr3_result, rotr3_result);
    }

    #[test]
    fn test_sigma1_lower_basic() {
        let sigma1_lower = Sigma1Lower_2Limb::new();

        // Test on typical message word
        let x = 0xABCDEF01_u32;
        let x_lo = (x & 0xFFFF) as u64;
        let x_hi = (x >> 16) as u64;

        let witness = sigma1_lower.generate_witness_full(&[x_lo, x_hi]).unwrap();

        // Verify against reference: σ1(x) = ROTR17(x) ^ ROTR19(x) ^ SHR10(x)
        let rotr17 = x.rotate_right(17);
        let rotr19 = x.rotate_right(19);
        let shr10 = x >> 10;
        let expected = rotr17 ^ rotr19 ^ shr10;

        let result = (witness.sigma1_lower_lo as u32) | ((witness.sigma1_lower_hi as u32) << 16);
        assert_eq!(result, expected);
    }

    #[test]
    fn test_sigma1_lower_rotr17_composition() {
        // Verify ROTR17 = ROTR16 + ROTR1
        let sigma1_lower = Sigma1Lower_2Limb::new();

        let x = 0xFEDCBA98_u32;
        let x_lo = (x & 0xFFFF) as u64;
        let x_hi = (x >> 16) as u64;

        let witness = sigma1_lower.generate_witness_full(&[x_lo, x_hi]).unwrap();

        // ROTR17 via composition
        let composed = (witness.rotr17_lo as u32) | ((witness.rotr17_hi as u32) << 16);

        // ROTR17 direct
        let direct = x.rotate_right(17);

        assert_eq!(composed, direct);
    }

    #[test]
    fn test_sigma1_lower_rotr19_composition() {
        // Verify ROTR19 = ROTR16 + ROTR3
        let sigma1_lower = Sigma1Lower_2Limb::new();

        let x = 0x13579BDF_u32;
        let x_lo = (x & 0xFFFF) as u64;
        let x_hi = (x >> 16) as u64;

        let witness = sigma1_lower.generate_witness_full(&[x_lo, x_hi]).unwrap();

        // ROTR19 via composition
        let composed = (witness.rotr19_lo as u32) | ((witness.rotr19_hi as u32) << 16);

        // ROTR19 direct
        let direct = x.rotate_right(19);

        assert_eq!(composed, direct);
    }

    #[test]
    fn test_sigma1_lower_shr10_vs_rotr() {
        // Verify that SHR10 differs from ROTR10 (bits are lost, not wrapped)
        let sigma1_lower = Sigma1Lower_2Limb::new();

        let x = 0x000003FF_u32; // Only low 10 bits set
        let x_lo = (x & 0xFFFF) as u64;
        let x_hi = (x >> 16) as u64;

        let witness = sigma1_lower.generate_witness_full(&[x_lo, x_hi]).unwrap();

        // SHR10 should be 0 (bits shifted out)
        let shr10_result = (witness.shr10_lo as u32) | ((witness.shr10_hi as u32) << 16);
        assert_eq!(shr10_result, 0);

        // But ROTR10 would wrap bits to high end
        let rotr10_result = x.rotate_right(10);
        assert_eq!(rotr10_result, 0xFFC00000);
        assert_ne!(shr10_result, rotr10_result);
    }

    #[test]
    fn test_all_sigma_functions_message_schedule() {
        // Test all sigma functions on typical message schedule values
        let sigma0_lower = Sigma0Lower_2Limb::new();
        let sigma1_lower = Sigma1Lower_2Limb::new();

        let test_words = [
            0x61626380_u32, // Message block start
            0x00000000_u32,
            0x00000000_u32,
            0x00000018_u32, // Length (24 bits)
        ];

        for &w in &test_words {
            let w_lo = (w & 0xFFFF) as u64;
            let w_hi = (w >> 16) as u64;

            // Test σ0
            let witness0 = sigma0_lower.generate_witness_full(&[w_lo, w_hi]).unwrap();
            let result0 = (witness0.sigma0_lower_lo as u32) | ((witness0.sigma0_lower_hi as u32) << 16);
            let expected0 = w.rotate_right(7) ^ w.rotate_right(18) ^ (w >> 3);
            assert_eq!(result0, expected0, "σ0 failed on 0x{:08X}", w);

            // Test σ1
            let witness1 = sigma1_lower.generate_witness_full(&[w_lo, w_hi]).unwrap();
            let result1 = (witness1.sigma1_lower_lo as u32) | ((witness1.sigma1_lower_hi as u32) << 16);
            let expected1 = w.rotate_right(17) ^ w.rotate_right(19) ^ (w >> 10);
            assert_eq!(result1, expected1, "σ1 failed on 0x{:08X}", w);
        }
    }

    #[test]
    fn test_round_function_basic() {
        // Test one round with SHA-256 initial state and first round constant
        let round = Sha256Round::new();

        // SHA-256 initial hash values (H0)
        let a = 0x6A09E667_u32;
        let b = 0xBB67AE85_u32;
        let c = 0x3C6EF372_u32;
        let d = 0xA54FF53A_u32;
        let e = 0x510E527F_u32;
        let f = 0x9B05688C_u32;
        let g = 0x1F83D9AB_u32;
        let h = 0x5BE0CD19_u32;

        // First round constant K[0]
        let k = 0x428A2F98_u32;

        // Example message word W[0] (from "abc" test)
        let w = 0x61626380_u32;

        // Convert to limbs
        let inputs = vec![
            (a & 0xFFFF) as u64,
            (a >> 16) as u64,
            (b & 0xFFFF) as u64,
            (b >> 16) as u64,
            (c & 0xFFFF) as u64,
            (c >> 16) as u64,
            (d & 0xFFFF) as u64,
            (d >> 16) as u64,
            (e & 0xFFFF) as u64,
            (e >> 16) as u64,
            (f & 0xFFFF) as u64,
            (f >> 16) as u64,
            (g & 0xFFFF) as u64,
            (g >> 16) as u64,
            (h & 0xFFFF) as u64,
            (h >> 16) as u64,
            (k & 0xFFFF) as u64,
            (k >> 16) as u64,
            (w & 0xFFFF) as u64,
            (w >> 16) as u64,
        ];

        let witness = round.generate_witness_full(&inputs).unwrap();

        // Verify against reference SHA-256 computation
        // T1 = h + Σ1(e) + Ch(e,f,g) + K + W
        let sigma1_e = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch_efg = (e & f) ^ (!e & g);
        let t1 = h
            .wrapping_add(sigma1_e)
            .wrapping_add(ch_efg)
            .wrapping_add(k)
            .wrapping_add(w);

        // T2 = Σ0(a) + Maj(a,b,c)
        let sigma0_a = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj_abc = (a & b) ^ (a & c) ^ (b & c);
        let t2 = sigma0_a.wrapping_add(maj_abc);

        // Verify T1 and T2
        let witness_t1 = ((witness.t1_hi as u32) << 16) | (witness.t1_lo as u32);
        let witness_t2 = ((witness.t2_hi as u32) << 16) | (witness.t2_lo as u32);
        assert_eq!(witness_t1, t1);
        assert_eq!(witness_t2, t2);

        // Verify new state
        let new_a_expected = t1.wrapping_add(t2);
        let new_e_expected = d.wrapping_add(t1);

        let witness_new_a = ((witness.new_a_hi as u32) << 16) | (witness.new_a_lo as u32);
        let witness_new_e = ((witness.new_e_hi as u32) << 16) | (witness.new_e_lo as u32);

        assert_eq!(witness_new_a, new_a_expected);
        assert_eq!(witness_new_e, new_e_expected);

        // Verify register rotation
        let witness_new_b = ((witness.new_b_hi as u32) << 16) | (witness.new_b_lo as u32);
        let witness_new_c = ((witness.new_c_hi as u32) << 16) | (witness.new_c_lo as u32);
        let witness_new_d = ((witness.new_d_hi as u32) << 16) | (witness.new_d_lo as u32);
        let witness_new_f = ((witness.new_f_hi as u32) << 16) | (witness.new_f_lo as u32);
        let witness_new_g = ((witness.new_g_hi as u32) << 16) | (witness.new_g_lo as u32);
        let witness_new_h = ((witness.new_h_hi as u32) << 16) | (witness.new_h_lo as u32);

        assert_eq!(witness_new_b, a); // b = old a
        assert_eq!(witness_new_c, b); // c = old b
        assert_eq!(witness_new_d, c); // d = old c
        assert_eq!(witness_new_f, e); // f = old e
        assert_eq!(witness_new_g, f); // g = old f
        assert_eq!(witness_new_h, g); // h = old g
    }

    #[test]
    fn test_round_function_intermediate_values() {
        // Test that all intermediate values are computed correctly
        let round = Sha256Round::new();

        let a = 0x12345678_u32;
        let b = 0x9ABCDEF0_u32;
        let c = 0x11111111_u32;
        let d = 0x22222222_u32;
        let e = 0x33333333_u32;
        let f = 0x44444444_u32;
        let g = 0x55555555_u32;
        let h = 0x66666666_u32;
        let k = 0x77777777_u32;
        let w = 0x88888888_u32;

        let inputs = vec![
            (a & 0xFFFF) as u64,
            (a >> 16) as u64,
            (b & 0xFFFF) as u64,
            (b >> 16) as u64,
            (c & 0xFFFF) as u64,
            (c >> 16) as u64,
            (d & 0xFFFF) as u64,
            (d >> 16) as u64,
            (e & 0xFFFF) as u64,
            (e >> 16) as u64,
            (f & 0xFFFF) as u64,
            (f >> 16) as u64,
            (g & 0xFFFF) as u64,
            (g >> 16) as u64,
            (h & 0xFFFF) as u64,
            (h >> 16) as u64,
            (k & 0xFFFF) as u64,
            (k >> 16) as u64,
            (w & 0xFFFF) as u64,
            (w >> 16) as u64,
        ];

        let witness = round.generate_witness_full(&inputs).unwrap();

        // Verify Σ1(e)
        let expected_sigma1_e = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let witness_sigma1_e = ((witness.sigma1_e_hi as u32) << 16) | (witness.sigma1_e_lo as u32);
        assert_eq!(witness_sigma1_e, expected_sigma1_e);

        // Verify Ch(e,f,g)
        let expected_ch = (e & f) ^ (!e & g);
        let witness_ch = ((witness.ch_efg_hi as u32) << 16) | (witness.ch_efg_lo as u32);
        assert_eq!(witness_ch, expected_ch);

        // Verify Σ0(a)
        let expected_sigma0_a = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let witness_sigma0_a = ((witness.sigma0_a_hi as u32) << 16) | (witness.sigma0_a_lo as u32);
        assert_eq!(witness_sigma0_a, expected_sigma0_a);

        // Verify Maj(a,b,c)
        let expected_maj = (a & b) ^ (a & c) ^ (b & c);
        let witness_maj = ((witness.maj_abc_hi as u32) << 16) | (witness.maj_abc_lo as u32);
        assert_eq!(witness_maj, expected_maj);
    }

    #[test]
    fn test_round_function_all_zeros() {
        // Edge case: all zeros
        let round = Sha256Round::new();
        let inputs = vec![0_u64; 20];
        let witness = round.generate_witness_full(&inputs).unwrap();

        // All outputs should be zero
        assert_eq!(witness.new_a_lo, 0);
        assert_eq!(witness.new_a_hi, 0);
        assert_eq!(witness.t1_lo, 0);
        assert_eq!(witness.t1_hi, 0);
        assert_eq!(witness.t2_lo, 0);
        assert_eq!(witness.t2_hi, 0);
    }

    #[test]
    fn test_message_schedule_word_basic() {
        // Test message schedule expansion for W[16]
        // Using "abc" message as reference
        let msg_sched = MessageScheduleWord::new();

        // For "abc" (0x61626380), the first 16 words are mostly zeros
        // W[0] = 0x61626380, W[1..15] = 0
        let w_0 = 0x61626380_u32;
        let w_zeros = 0x00000000_u32;

        // W[16] = σ1(W[14]) + W[9] + σ0(W[1]) + W[0]
        // W[14] = 0, W[9] = 0, W[1] = 0, W[0] = 0x61626380
        let inputs = vec![
            (w_zeros & 0xFFFF) as u64, // W[14]_lo (t-2)
            (w_zeros >> 16) as u64,    // W[14]_hi
            (w_zeros & 0xFFFF) as u64, // W[9]_lo (t-7)
            (w_zeros >> 16) as u64,    // W[9]_hi
            (w_zeros & 0xFFFF) as u64, // W[1]_lo (t-15)
            (w_zeros >> 16) as u64,    // W[1]_hi
            (w_0 & 0xFFFF) as u64,     // W[0]_lo (t-16)
            (w_0 >> 16) as u64,        // W[0]_hi
        ];

        let witness = msg_sched.generate_witness_full(&inputs).unwrap();

        // Compute expected value
        let sigma1_w14 = w_zeros.rotate_right(17) ^ w_zeros.rotate_right(19) ^ (w_zeros >> 10);
        let sigma0_w1 = w_zeros.rotate_right(7) ^ w_zeros.rotate_right(18) ^ (w_zeros >> 3);
        let expected_w16 = sigma1_w14
            .wrapping_add(w_zeros)
            .wrapping_add(sigma0_w1)
            .wrapping_add(w_0);

        let witness_w16 = ((witness.w_t_hi as u32) << 16) | (witness.w_t_lo as u32);
        assert_eq!(witness_w16, expected_w16);
    }

    #[test]
    fn test_message_schedule_word_nonzero() {
        // Test with non-zero inputs
        let msg_sched = MessageScheduleWord::new();

        let w_t_minus_2 = 0x12345678_u32;
        let w_t_minus_7 = 0x9ABCDEF0_u32;
        let w_t_minus_15 = 0x11111111_u32;
        let w_t_minus_16 = 0x22222222_u32;

        let inputs = vec![
            (w_t_minus_2 & 0xFFFF) as u64,
            (w_t_minus_2 >> 16) as u64,
            (w_t_minus_7 & 0xFFFF) as u64,
            (w_t_minus_7 >> 16) as u64,
            (w_t_minus_15 & 0xFFFF) as u64,
            (w_t_minus_15 >> 16) as u64,
            (w_t_minus_16 & 0xFFFF) as u64,
            (w_t_minus_16 >> 16) as u64,
        ];

        let witness = msg_sched.generate_witness_full(&inputs).unwrap();

        // Verify against reference computation
        let sigma1_w2 =
            w_t_minus_2.rotate_right(17) ^ w_t_minus_2.rotate_right(19) ^ (w_t_minus_2 >> 10);
        let sigma0_w15 =
            w_t_minus_15.rotate_right(7) ^ w_t_minus_15.rotate_right(18) ^ (w_t_minus_15 >> 3);
        let expected_w_t = sigma1_w2
            .wrapping_add(w_t_minus_7)
            .wrapping_add(sigma0_w15)
            .wrapping_add(w_t_minus_16);

        let witness_w_t = ((witness.w_t_hi as u32) << 16) | (witness.w_t_lo as u32);
        assert_eq!(witness_w_t, expected_w_t);

        // Verify intermediate values
        let witness_sigma1 = ((witness.sigma1_w2_hi as u32) << 16) | (witness.sigma1_w2_lo as u32);
        let witness_sigma0 =
            ((witness.sigma0_w15_hi as u32) << 16) | (witness.sigma0_w15_lo as u32);
        assert_eq!(witness_sigma1, sigma1_w2);
        assert_eq!(witness_sigma0, sigma0_w15);
    }

    #[test]
    fn test_message_schedule_sequence() {
        // Test expanding a short sequence W[16], W[17], W[18]
        let msg_sched = MessageScheduleWord::new();

        // Start with first 16 words from "abc" message
        let mut w = [0_u32; 64];
        w[0] = 0x61626380; // "abc\x80"
        w[15] = 0x00000018; // Message length in bits (24 = 0x18)

        // Expand W[16]
        let inputs_16 = vec![
            (w[14] & 0xFFFF) as u64,
            (w[14] >> 16) as u64,
            (w[9] & 0xFFFF) as u64,
            (w[9] >> 16) as u64,
            (w[1] & 0xFFFF) as u64,
            (w[1] >> 16) as u64,
            (w[0] & 0xFFFF) as u64,
            (w[0] >> 16) as u64,
        ];
        let witness_16 = msg_sched.generate_witness_full(&inputs_16).unwrap();
        w[16] = ((witness_16.w_t_hi as u32) << 16) | (witness_16.w_t_lo as u32);

        // Compute reference W[16]
        let ref_w16 = {
            let sigma1_w14 = w[14].rotate_right(17) ^ w[14].rotate_right(19) ^ (w[14] >> 10);
            let sigma0_w1 = w[1].rotate_right(7) ^ w[1].rotate_right(18) ^ (w[1] >> 3);
            sigma1_w14
                .wrapping_add(w[9])
                .wrapping_add(sigma0_w1)
                .wrapping_add(w[0])
        };
        assert_eq!(w[16], ref_w16);

        // Expand W[17]
        let inputs_17 = vec![
            (w[15] & 0xFFFF) as u64,
            (w[15] >> 16) as u64,
            (w[10] & 0xFFFF) as u64,
            (w[10] >> 16) as u64,
            (w[2] & 0xFFFF) as u64,
            (w[2] >> 16) as u64,
            (w[1] & 0xFFFF) as u64,
            (w[1] >> 16) as u64,
        ];
        let witness_17 = msg_sched.generate_witness_full(&inputs_17).unwrap();
        w[17] = ((witness_17.w_t_hi as u32) << 16) | (witness_17.w_t_lo as u32);

        let ref_w17 = {
            let sigma1_w15 = w[15].rotate_right(17) ^ w[15].rotate_right(19) ^ (w[15] >> 10);
            let sigma0_w2 = w[2].rotate_right(7) ^ w[2].rotate_right(18) ^ (w[2] >> 3);
            sigma1_w15
                .wrapping_add(w[10])
                .wrapping_add(sigma0_w2)
                .wrapping_add(w[1])
        };
        assert_eq!(w[17], ref_w17);
    }

    // ========================================================================
    // Full SHA-256 Hash Tests
    // ========================================================================

    #[test]
    fn test_sha256_padding_empty() {
        // Empty message should pad to 64 bytes
        let padded = Sha256Hash2Limb::pad_message(b"");
        assert_eq!(padded.len(), 64);
        assert_eq!(padded[0], 0x80); // First byte after message
        assert_eq!(&padded[56..64], &[0, 0, 0, 0, 0, 0, 0, 0]); // Length = 0
    }

    #[test]
    fn test_sha256_padding_abc() {
        // "abc" message
        let padded = Sha256Hash2Limb::pad_message(b"abc");
        assert_eq!(padded.len(), 64);
        assert_eq!(&padded[0..3], b"abc");
        assert_eq!(padded[3], 0x80);
        // Length in bits = 24 = 0x18
        assert_eq!(&padded[56..64], &[0, 0, 0, 0, 0, 0, 0, 24]);
    }

    #[test]
    fn test_sha256_padding_long_message() {
        // Message longer than 55 bytes requires 2 blocks
        let msg = vec![b'a'; 60];
        let padded = Sha256Hash2Limb::pad_message(&msg);
        assert_eq!(padded.len(), 128); // 2 blocks
        assert_eq!(padded[60], 0x80);
        // Length in bits = 480 = 0x1E0
        assert_eq!(&padded[120..128], &[0, 0, 0, 0, 0, 0, 0x01, 0xE0]);
    }

    #[test]
    fn test_sha256_hash_empty() {
        // SHA-256("") = e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
        let hasher = Sha256Hash2Limb::new();
        let hash = hasher.hash(b"").unwrap();

        let expected = [
            0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14,
            0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9, 0x24,
            0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c,
            0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55,
        ];

        assert_eq!(hash, expected);
    }

    #[test]
    fn test_sha256_hash_abc() {
        // SHA-256("abc") = ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
        let hasher = Sha256Hash2Limb::new();
        let hash = hasher.hash(b"abc").unwrap();

        let expected = [
            0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea,
            0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
            0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c,
            0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad,
        ];

        assert_eq!(hash, expected);
    }

    #[test]
    fn test_sha256_hash_abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq() {
        // SHA-256("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")
        // = 248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1
        let hasher = Sha256Hash2Limb::new();
        let hash = hasher.hash(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq").unwrap();

        let expected = [
            0x24, 0x8d, 0x6a, 0x61, 0xd2, 0x06, 0x38, 0xb8,
            0xe5, 0xc0, 0x26, 0x93, 0x0c, 0x3e, 0x60, 0x39,
            0xa3, 0x3c, 0xe4, 0x59, 0x64, 0xff, 0x21, 0x67,
            0xf6, 0xec, 0xed, 0xd4, 0x19, 0xdb, 0x06, 0xc1,
        ];

        assert_eq!(hash, expected);
    }

    #[test]
    fn test_sha256_witness_abc() {
        // Test witness generation for "abc"
        let hasher = Sha256Hash2Limb::new();
        let witness = hasher.generate_witness_full(b"abc").unwrap();

        // Verify basic properties
        assert_eq!(witness.message, b"abc");
        assert_eq!(witness.num_blocks, 1);
        assert_eq!(witness.padded_message.len(), 64);

        // Should have 64 rounds for 1 block
        assert_eq!(witness.round_witnesses.len(), 64);

        // Should have 48 message schedule expansions (W[16..63])
        assert_eq!(witness.message_schedule_witnesses.len(), 48);

        // Verify final hash
        let expected_hash = [
            0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223,
            0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad,
        ];
        assert_eq!(witness.final_hash, expected_hash);
    }

    #[test]
    fn test_sha256_witness_multi_block() {
        // Test with message that spans 2 blocks
        // "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" is 56 bytes
        // After adding 0x80 byte: 57 bytes > 56, so needs 2 blocks
        let hasher = Sha256Hash2Limb::new();
        let message = b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
        let witness = hasher.generate_witness_full(message).unwrap();

        assert_eq!(witness.num_blocks, 2); // 56 + 1 byte = 57 > 56, needs 2 blocks
        assert_eq!(witness.round_witnesses.len(), 128); // 64 rounds × 2 blocks
        assert_eq!(witness.message_schedule_witnesses.len(), 96); // 48 × 2 blocks

        // Test a message that fits in 1 block
        let short_message = b"abc"; // 3 bytes, easily fits in 1 block
        let witness2 = hasher.generate_witness_full(short_message).unwrap();
        assert_eq!(witness2.num_blocks, 1);
        assert_eq!(witness2.round_witnesses.len(), 64);
        assert_eq!(witness2.message_schedule_witnesses.len(), 48);
    }

    #[test]
    fn test_sha256_constants() {
        // Verify K[0] and H0[0] are correct
        assert_eq!(K[0], 0x428a2f98);
        assert_eq!(K[63], 0xc67178f2);
        assert_eq!(H0[0], 0x6a09e667);
        assert_eq!(H0[7], 0x5be0cd19);
    }

    #[test]
    fn test_sha256_bytes_to_word() {
        let bytes = [0x12, 0x34, 0x56, 0x78];
        let word = Sha256Hash2Limb::bytes_to_word(&bytes);
        assert_eq!(word, 0x12345678);
    }
}
