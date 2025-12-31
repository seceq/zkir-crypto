//! SHR (Shift Right) witness generation for 2-limb representation
//!
//! This module implements witness generation for SHA-256 shift operations:
//! - SHR3 (used in σ0 message schedule function)
//! - SHR10 (used in σ1 message schedule function)
//!
//! ## SHR-n Constraint Pattern
//!
//! Given input limbs (in_lo, in_hi), compute SHR-n (logical right shift):
//!
//! 1. **Decompose high limb:** in_hi = q_hi * 2^n + r_hi
//!    where r_hi is n-bit remainder, q_hi is (16-n)-bit quotient
//!
//! 2. **Recombine shifted:** out_lo = r_hi * 2^(16-n) + (in_lo >> n)
//!                           out_hi = q_hi
//!
//! 3. **Range checks:** r_hi ∈ [0, 2^n), q_hi ∈ [0, 2^(16-n))
//!
//! Total wires per SHR-n: 6 (in_lo, in_hi, out_lo, out_hi, q_hi, r_hi)
//!
//! Note: SHR differs from ROTR in that bits shifted out are lost (filled with zeros),
//! not wrapped around.

use super::{fits_in_bits, is_in_m31, Gadget};

/// SHR-n gadget for 2-limb representation
#[derive(Debug)]
pub struct Shr2Limb {
    /// Shift amount (3 or 10 for SHA-256)
    pub n: u32,
}

impl Shr2Limb {
    /// Create a new SHR-n gadget
    pub fn new(n: u32) -> Result<Self, String> {
        match n {
            3 | 10 => Ok(Self { n }),
            _ => Err(format!("Unsupported shift amount: {} (only 3 and 10 supported)", n)),
        }
    }
}

impl Gadget for Shr2Limb {
    fn num_inputs(&self) -> usize {
        2 // in_lo, in_hi
    }

    fn num_outputs(&self) -> usize {
        2 // out_lo, out_hi
    }

    fn num_wires(&self) -> usize {
        6 // in_lo, in_hi, out_lo, out_hi, q_hi, r_hi
    }

    fn generate_witness(&self, inputs: &[u64]) -> Result<Vec<u64>, String> {
        if inputs.len() != 2 {
            return Err(format!("Expected 2 inputs, got {}", inputs.len()));
        }

        let in_lo = inputs[0];
        let in_hi = inputs[1];

        // Validate inputs are in M31 field and fit in 16 bits
        if !is_in_m31(in_lo) || !is_in_m31(in_hi) {
            return Err("Inputs must be in M31 field".to_string());
        }
        if !fits_in_bits(in_lo, 16) || !fits_in_bits(in_hi, 16) {
            return Err("Inputs must fit in 16 bits".to_string());
        }

        let n = self.n as u64;
        let divisor = 1u64 << n; // 2^n

        // Decompose high limb: in_hi = q_hi * 2^n + r_hi
        let q_hi = in_hi / divisor;
        let r_hi = in_hi % divisor;

        // Shift low limb (bits lost)
        let shifted_lo = in_lo >> n;

        // Recombine: out_lo = r_hi * 2^(16-n) + (in_lo >> n)
        let shift_amount = 16 - n;
        let out_lo = (r_hi << shift_amount) + shifted_lo;

        // out_hi is just the quotient (high bits shifted down)
        let out_hi = q_hi;

        // Validate outputs
        if !fits_in_bits(out_lo, 16) || !fits_in_bits(out_hi, 16) {
            return Err(format!(
                "Output overflow: out_lo={}, out_hi={} (should be 16-bit)",
                out_lo, out_hi
            ));
        }

        // Validate range checks
        if !fits_in_bits(r_hi, n as u32) {
            return Err(format!(
                "Remainder overflow: r_hi={} (should be {}-bit)",
                r_hi, n
            ));
        }
        if !fits_in_bits(q_hi, shift_amount as u32) {
            return Err(format!(
                "Quotient overflow: q_hi={} (should be {}-bit)",
                q_hi, shift_amount
            ));
        }

        // Wire layout: [in_lo, in_hi, out_lo, out_hi, q_hi, r_hi]
        Ok(vec![in_lo, in_hi, out_lo, out_hi, q_hi, r_hi])
    }

    fn verify_witness(&self, witness: &[u64]) -> bool {
        if witness.len() != 6 {
            return false;
        }

        let in_lo = witness[0];
        let in_hi = witness[1];
        let out_lo = witness[2];
        let out_hi = witness[3];
        let q_hi = witness[4];
        let r_hi = witness[5];

        let n = self.n as u64;
        let divisor = 1u64 << n;
        let shift_amount = 16 - n;

        // Verify high limb decomposition: in_hi = q_hi * divisor + r_hi
        if in_hi != q_hi * divisor + r_hi {
            return false;
        }

        // Verify output high limb: out_hi = q_hi
        if out_hi != q_hi {
            return false;
        }

        // Verify output low limb: out_lo = r_hi * 2^(16-n) + (in_lo >> n)
        let shifted_lo = in_lo >> n;
        if out_lo != (r_hi << shift_amount) + shifted_lo {
            return false;
        }

        // Verify range checks
        if !fits_in_bits(r_hi, n as u32) || !fits_in_bits(q_hi, shift_amount as u32) {
            return false;
        }

        true
    }
}

/// Helper: Verify SHR-n matches reference implementation
pub fn verify_shr_correctness(n: u32, in_lo: u16, in_hi: u16) -> bool {
    let gadget = match Shr2Limb::new(n) {
        Ok(g) => g,
        Err(_) => return false,
    };

    let inputs = vec![in_lo as u64, in_hi as u64];
    let witness = match gadget.generate_witness(&inputs) {
        Ok(w) => w,
        Err(_) => return false,
    };

    // Reconstruct 32-bit value
    let input_32 = (in_lo as u32) | ((in_hi as u32) << 16);
    let shifted_32 = input_32 >> n;

    // Extract output limbs from witness
    let out_lo = witness[2] as u16;
    let out_hi = witness[3] as u16;
    let output_32 = (out_lo as u32) | ((out_hi as u32) << 16);

    output_32 == shifted_32
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_shr3_basic() {
        let gadget = Shr2Limb::new(3).unwrap();
        let inputs = vec![0x1234, 0xABCD]; // in_lo, in_hi

        let witness = gadget.generate_witness(&inputs).unwrap();
        assert_eq!(witness.len(), 6);

        // Verify witness satisfies constraints
        assert!(gadget.verify_witness(&witness));

        // Verify correctness against reference
        assert!(verify_shr_correctness(3, 0x1234, 0xABCD));
    }

    #[test]
    fn test_shr10_basic() {
        let gadget = Shr2Limb::new(10).unwrap();
        let inputs = vec![0x1234, 0xABCD];

        let witness = gadget.generate_witness(&inputs).unwrap();
        assert_eq!(witness.len(), 6);

        assert!(gadget.verify_witness(&witness));
        assert!(verify_shr_correctness(10, 0x1234, 0xABCD));
    }

    #[test]
    fn test_shr3_fills_with_zeros() {
        // SHR should fill high bits with zeros (unlike ROTR)
        let gadget = Shr2Limb::new(3).unwrap();

        // Input: 0x00000007 (only low 3 bits set)
        let inputs = vec![0x0007, 0x0000];
        let witness = gadget.generate_witness(&inputs).unwrap();

        // After SHR3, should be 0x00000000 (bits shifted out, not wrapped)
        let out_lo = witness[2];
        let out_hi = witness[3];
        assert_eq!(out_lo, 0);
        assert_eq!(out_hi, 0);
    }

    #[test]
    fn test_shr10_fills_with_zeros() {
        // Test that low 10 bits are lost
        let gadget = Shr2Limb::new(10).unwrap();

        // Input: 0x000003FF (only low 10 bits set)
        let inputs = vec![0x03FF, 0x0000];
        let witness = gadget.generate_witness(&inputs).unwrap();

        // After SHR10, should be 0
        assert_eq!(witness[2], 0);
        assert_eq!(witness[3], 0);
    }

    #[test]
    fn test_shr_vs_rotr() {
        // Demonstrate difference: SHR loses bits, ROTR wraps them
        let value = 0x00000007_u32; // Binary: ...0111

        // SHR3: shifts out all bits → 0
        let shr_result = value >> 3;
        assert_eq!(shr_result, 0);

        // ROTR3: wraps bits to high end → 0xE0000000
        let rotr_result = value.rotate_right(3);
        assert_eq!(rotr_result, 0xE0000000);

        // Verify SHR gadget matches SHR behavior
        assert!(verify_shr_correctness(3, 0x0007, 0x0000));
    }

    #[test]
    fn test_shr3_sha256_pattern() {
        // Test SHR3 on typical SHA-256 values
        let test_values = [
            0x12345678_u32,
            0xABCDEF01_u32,
            0x6A09E667_u32, // H[0]
            0xFFFFFFFF_u32,
        ];

        for &val in &test_values {
            let in_lo = (val & 0xFFFF) as u16;
            let in_hi = (val >> 16) as u16;
            assert!(
                verify_shr_correctness(3, in_lo, in_hi),
                "SHR3 failed on 0x{:08X}",
                val
            );
        }
    }

    #[test]
    fn test_shr10_sha256_pattern() {
        // Test SHR10 on typical SHA-256 values
        let test_values = [
            0x12345678_u32,
            0xABCDEF01_u32,
            0x9B05688C_u32, // H[5]
            0xFFFFFFFF_u32,
        ];

        for &val in &test_values {
            let in_lo = (val & 0xFFFF) as u16;
            let in_hi = (val >> 16) as u16;
            assert!(
                verify_shr_correctness(10, in_lo, in_hi),
                "SHR10 failed on 0x{:08X}",
                val
            );
        }
    }

    #[test]
    fn test_shr_all_zeros() {
        assert!(verify_shr_correctness(3, 0x0000, 0x0000));
        assert!(verify_shr_correctness(10, 0x0000, 0x0000));
    }

    #[test]
    fn test_shr_all_ones() {
        // SHR of all 1s should shift in zeros from left
        let gadget3 = Shr2Limb::new(3).unwrap();
        let witness3 = gadget3.generate_witness(&[0xFFFF, 0xFFFF]).unwrap();
        let result3 = (witness3[2] as u32) | ((witness3[3] as u32) << 16);
        assert_eq!(result3, 0xFFFFFFFF >> 3);

        let gadget10 = Shr2Limb::new(10).unwrap();
        let witness10 = gadget10.generate_witness(&[0xFFFF, 0xFFFF]).unwrap();
        let result10 = (witness10[2] as u32) | ((witness10[3] as u32) << 16);
        assert_eq!(result10, 0xFFFFFFFF >> 10);
    }

    #[test]
    fn test_invalid_shift_amount() {
        let result = Shr2Limb::new(5);
        assert!(result.is_err());
        assert!(result.unwrap_err().contains("Unsupported shift amount"));

        assert!(Shr2Limb::new(16).is_err());
        assert!(Shr2Limb::new(32).is_err());
    }

    #[test]
    fn test_invalid_inputs() {
        let gadget = Shr2Limb::new(3).unwrap();

        // Wrong number of inputs
        let result = gadget.generate_witness(&[0x1234]);
        assert!(result.is_err());

        // Input too large (exceeds 16 bits)
        let result = gadget.generate_witness(&[0x10000, 0x1234]);
        assert!(result.is_err());
    }

    #[test]
    fn test_shr_witness_wire_count() {
        let shr3 = Shr2Limb::new(3).unwrap();
        assert_eq!(shr3.num_wires(), 6);
        assert_eq!(shr3.num_inputs(), 2);
        assert_eq!(shr3.num_outputs(), 2);

        let shr10 = Shr2Limb::new(10).unwrap();
        assert_eq!(shr10.num_wires(), 6);
    }
}
