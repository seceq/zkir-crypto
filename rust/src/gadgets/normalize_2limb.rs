//! Normalization witness generation for 2-limb representation
//!
//! After addition operations, limbs may exceed 16 bits and need normalization
//! to extract carries and maintain the 16-bit limb invariant.
//!
//! ## Normalization Constraint Pattern
//!
//! Given an unnormalized low limb `lo_unnorm` (up to 30 bits due to M31 headroom):
//!
//! 1. **Extract carry:** lo_unnorm = lo_norm + carry * 2^16
//!    where lo_norm ∈ [0, 2^16) and carry ∈ [0, 2^14)
//!
//! 2. **Update high limb:** hi_new = hi_unnorm + carry
//!
//! The 14-bit carry limit comes from M31 headroom: we can accumulate up to
//! 2^14 = 16,384 additions before needing to normalize the high limb.

use super::{fits_in_bits, is_in_m31, Gadget};

/// Normalize2Limb gadget for carry extraction
pub struct Normalize2Limb {}

impl Normalize2Limb {
    /// Create a new Normalize2Limb gadget
    pub fn new() -> Self {
        Self {}
    }
}

impl Gadget for Normalize2Limb {
    fn num_inputs(&self) -> usize {
        2 // lo_unnorm, hi_unnorm
    }

    fn num_outputs(&self) -> usize {
        2 // lo_norm, hi_norm
    }

    fn num_wires(&self) -> usize {
        5 // lo_unnorm, hi_unnorm, lo_norm, hi_norm, carry
    }

    fn generate_witness(&self, inputs: &[u64]) -> Result<Vec<u64>, String> {
        if inputs.len() != 2 {
            return Err(format!("Expected 2 inputs, got {}", inputs.len()));
        }

        let lo_unnorm = inputs[0];
        let hi_unnorm = inputs[1];

        // Validate inputs are in M31 field
        if !is_in_m31(lo_unnorm) || !is_in_m31(hi_unnorm) {
            return Err("Inputs must be in M31 field".to_string());
        }

        // Validate low limb fits in 30 bits (M31 headroom)
        if !fits_in_bits(lo_unnorm, 30) {
            return Err(format!(
                "Low limb {} exceeds 30-bit headroom",
                lo_unnorm
            ));
        }

        // Extract carry: lo_unnorm = lo_norm + carry * 2^16
        let carry = lo_unnorm >> 16; // Bits [16..30]
        let lo_norm = lo_unnorm & 0xFFFF; // Bits [0..15]

        // Update high limb
        let hi_norm = hi_unnorm + carry;

        // Validate outputs
        if !fits_in_bits(lo_norm, 16) {
            return Err(format!(
                "Normalized low limb {} should be 16-bit",
                lo_norm
            ));
        }
        if !fits_in_bits(carry, 14) {
            return Err(format!(
                "Carry {} exceeds 14-bit limit (headroom violated)",
                carry
            ));
        }
        if !is_in_m31(hi_norm) {
            return Err(format!(
                "Normalized high limb {} exceeds M31 field",
                hi_norm
            ));
        }

        // Wire layout: [lo_unnorm, hi_unnorm, lo_norm, hi_norm, carry]
        Ok(vec![lo_unnorm, hi_unnorm, lo_norm, hi_norm, carry])
    }

    fn verify_witness(&self, witness: &[u64]) -> bool {
        if witness.len() != 5 {
            return false;
        }

        let lo_unnorm = witness[0];
        let hi_unnorm = witness[1];
        let lo_norm = witness[2];
        let hi_norm = witness[3];
        let carry = witness[4];

        // Verify decomposition: lo_unnorm = lo_norm + carry * 2^16
        if lo_unnorm != lo_norm + (carry << 16) {
            return false;
        }

        // Verify high limb update: hi_norm = hi_unnorm + carry
        if hi_norm != hi_unnorm + carry {
            return false;
        }

        // Verify range checks
        if !fits_in_bits(lo_norm, 16) {
            return false;
        }
        if !fits_in_bits(carry, 14) {
            return false;
        }

        true
    }
}

/// Helper: Normalize a 2-limb value after addition
pub fn normalize_word32(lo: u64, hi: u64) -> Result<(u64, u64), String> {
    let gadget = Normalize2Limb::new();
    let witness = gadget.generate_witness(&[lo, hi])?;

    // Extract normalized limbs
    let lo_norm = witness[2];
    let hi_norm = witness[3];

    Ok((lo_norm, hi_norm))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_normalize_no_carry() {
        let gadget = Normalize2Limb::new();
        let inputs = vec![0x1234, 0x5678]; // Both already normalized

        let witness = gadget.generate_witness(&inputs).unwrap();
        assert_eq!(witness.len(), 5);

        // No carry needed
        assert_eq!(witness[2], 0x1234); // lo_norm
        assert_eq!(witness[3], 0x5678); // hi_norm
        assert_eq!(witness[4], 0); // carry

        assert!(gadget.verify_witness(&witness));
    }

    #[test]
    fn test_normalize_with_carry() {
        let gadget = Normalize2Limb::new();
        let inputs = vec![0x1ABCD, 0x1000]; // lo has carry

        let witness = gadget.generate_witness(&inputs).unwrap();

        // lo_unnorm = 0x1ABCD = 0xABCD + 0x1 * 2^16
        assert_eq!(witness[2], 0xABCD); // lo_norm
        assert_eq!(witness[3], 0x1001); // hi_norm = 0x1000 + 0x1
        assert_eq!(witness[4], 0x1); // carry

        assert!(gadget.verify_witness(&witness));
    }

    #[test]
    fn test_normalize_max_carry() {
        let gadget = Normalize2Limb::new();

        // Maximum carry: 2^14 - 1 = 16383
        let max_carry = (1 << 14) - 1;
        let lo_unnorm = 0xFFFF + (max_carry << 16); // Max normalized + max carry
        let inputs = vec![lo_unnorm, 0];

        let witness = gadget.generate_witness(&inputs).unwrap();

        assert_eq!(witness[2], 0xFFFF); // lo_norm
        assert_eq!(witness[3], max_carry); // hi_norm = 0 + max_carry
        assert_eq!(witness[4], max_carry); // carry

        assert!(gadget.verify_witness(&witness));
    }

    #[test]
    fn test_normalize_addition_result() {
        // Simulate addition: a + b where both are 16-bit max
        let a_lo = 0xFFFF_u64;
        let b_lo = 0xFFFF_u64;
        let sum_lo = a_lo + b_lo; // 0x1FFFE

        let gadget = Normalize2Limb::new();
        let witness = gadget.generate_witness(&[sum_lo, 0]).unwrap();

        // sum_lo = 0x1FFFE = 0xFFFE + 1 * 2^16
        assert_eq!(witness[2], 0xFFFE); // lo_norm
        assert_eq!(witness[3], 1); // hi_norm = 0 + 1 (carry)
        assert_eq!(witness[4], 1); // carry

        assert!(gadget.verify_witness(&witness));
    }

    #[test]
    fn test_normalize_helper() {
        let (lo_norm, hi_norm) = normalize_word32(0x2ABCD, 0x5000).unwrap();

        assert_eq!(lo_norm, 0xABCD);
        assert_eq!(hi_norm, 0x5002); // 0x5000 + 2 (carry from bits [16,17] of lo)
    }

    #[test]
    fn test_normalize_all_zeros() {
        let gadget = Normalize2Limb::new();
        let witness = gadget.generate_witness(&[0, 0]).unwrap();

        assert_eq!(witness[2], 0); // lo_norm
        assert_eq!(witness[3], 0); // hi_norm
        assert_eq!(witness[4], 0); // carry

        assert!(gadget.verify_witness(&witness));
    }

    #[test]
    fn test_normalize_exceeds_headroom() {
        let gadget = Normalize2Limb::new();

        // Value exceeds 30-bit headroom
        let lo_too_large = 1u64 << 30;
        let result = gadget.generate_witness(&[lo_too_large, 0]);

        assert!(result.is_err());
        assert!(result.unwrap_err().contains("exceeds 30-bit headroom"));
    }

    #[test]
    fn test_normalize_carry_exceeds_14bit() {
        let gadget = Normalize2Limb::new();

        // Carry would exceed 14 bits (this violates headroom)
        let lo_invalid = 0xFFFF + ((1 << 14) << 16); // 16-bit max + 14-bit overflow
        let result = gadget.generate_witness(&[lo_invalid, 0]);

        // Should fail because it exceeds 30-bit headroom
        assert!(result.is_err());
    }

    #[test]
    fn test_multiple_additions_headroom() {
        // Test that we can accumulate multiple additions before normalizing
        let mut lo_accum = 0u64;
        let additions = [0xFFFF_u64; 10]; // Add max 16-bit value 10 times

        for &val in &additions {
            lo_accum += val;
        }

        // Should still be within 30-bit headroom
        assert!(fits_in_bits(lo_accum, 30));

        let (lo_norm, hi_norm) = normalize_word32(lo_accum, 0).unwrap();

        // Verify: 10 * 0xFFFF = 0x9FFF6, which normalizes to:
        // lo = 0xFFF6, hi = 0x9
        assert_eq!(lo_norm, 0xFFF6);
        assert_eq!(hi_norm, 0x9);
    }
}
