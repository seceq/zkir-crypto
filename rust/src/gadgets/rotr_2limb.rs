//! ROTR (Rotate Right) witness generation for 2-limb representation
//!
//! This module implements witness generation for all SHA-256 rotation gadgets:
//! - ROTR1, ROTR2, ROTR3, ROTR6, ROTR7, ROTR9, ROTR11, ROTR13
//! - ROTR16 (special case: limb swap, no decomposition needed)
//!
//! ## Constraint Pattern (for ROTR-n where n ≠ 16)
//!
//! Given input limbs (in_lo, in_hi), compute ROTR-n as follows:
//!
//! 1. **Decompose each limb:** in_lo = q_lo * 2^n + r_lo, in_hi = q_hi * 2^n + r_hi
//!    where r_lo, r_hi are n-bit remainders and q_lo, q_hi are (16-n)-bit quotients
//!
//! 2. **Recombine rotated:** out_lo = r_hi * 2^(16-n) + q_lo, out_hi = r_lo * 2^(16-n) + q_hi
//!
//! 3. **Range checks:** r_lo, r_hi ∈ [0, 2^n), q_lo, q_hi ∈ [0, 2^(16-n))
//!
//! Total wires per ROTR-n: 8 (in_lo, in_hi, out_lo, out_hi, q_lo, r_lo, q_hi, r_hi)

use super::{fits_in_bits, is_in_m31, Gadget};

/// ROTR-n gadget for 2-limb representation
#[derive(Debug)]
pub struct Rotr2Limb {
    /// Rotation amount (1, 2, 3, 6, 7, 9, 11, 13, or 16)
    pub n: u32,
}

impl Rotr2Limb {
    /// Create a new ROTR-n gadget
    pub fn new(n: u32) -> Result<Self, String> {
        match n {
            1 | 2 | 3 | 6 | 7 | 9 | 11 | 13 | 16 => Ok(Self { n }),
            _ => Err(format!("Unsupported rotation amount: {}", n)),
        }
    }

    /// ROTR16 is special: just swap limbs (no decomposition needed)
    fn is_rotr16(&self) -> bool {
        self.n == 16
    }
}

impl Gadget for Rotr2Limb {
    fn num_inputs(&self) -> usize {
        2 // in_lo, in_hi
    }

    fn num_outputs(&self) -> usize {
        2 // out_lo, out_hi
    }

    fn num_wires(&self) -> usize {
        if self.is_rotr16() {
            4 // in_lo, in_hi, out_lo, out_hi (no auxiliary wires)
        } else {
            8 // in_lo, in_hi, out_lo, out_hi, q_lo, r_lo, q_hi, r_hi
        }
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

        // Special case: ROTR16 = limb swap
        if self.is_rotr16() {
            let out_lo = in_hi;
            let out_hi = in_lo;
            return Ok(vec![in_lo, in_hi, out_lo, out_hi]);
        }

        // General case: Decompose and recombine
        let n = self.n as u64;
        let divisor = 1u64 << n; // 2^n

        // Decompose: in_lo = q_lo * 2^n + r_lo
        let q_lo = in_lo / divisor;
        let r_lo = in_lo % divisor;

        // Decompose: in_hi = q_hi * 2^n + r_hi
        let q_hi = in_hi / divisor;
        let r_hi = in_hi % divisor;

        // Recombine: out_lo = r_hi * 2^(16-n) + q_lo
        let shift = 16 - n;
        let out_lo = (r_hi << shift) + q_lo;

        // Recombine: out_hi = r_lo * 2^(16-n) + q_hi
        let out_hi = (r_lo << shift) + q_hi;

        // Validate outputs
        if !fits_in_bits(out_lo, 16) || !fits_in_bits(out_hi, 16) {
            return Err(format!(
                "Output overflow: out_lo={}, out_hi={} (should be 16-bit)",
                out_lo, out_hi
            ));
        }

        // Validate range checks
        if !fits_in_bits(r_lo, n as u32) || !fits_in_bits(r_hi, n as u32) {
            return Err(format!(
                "Remainder overflow: r_lo={}, r_hi={} (should be {}-bit)",
                r_lo, r_hi, n
            ));
        }
        if !fits_in_bits(q_lo, shift as u32) || !fits_in_bits(q_hi, shift as u32) {
            return Err(format!(
                "Quotient overflow: q_lo={}, q_hi={} (should be {}-bit)",
                q_lo, q_hi, shift
            ));
        }

        // Wire layout: [in_lo, in_hi, out_lo, out_hi, q_lo, r_lo, q_hi, r_hi]
        Ok(vec![in_lo, in_hi, out_lo, out_hi, q_lo, r_lo, q_hi, r_hi])
    }

    fn verify_witness(&self, witness: &[u64]) -> bool {
        let expected_len = self.num_wires();
        if witness.len() != expected_len {
            return false;
        }

        let in_lo = witness[0];
        let in_hi = witness[1];
        let out_lo = witness[2];
        let out_hi = witness[3];

        // ROTR16: just verify limb swap
        if self.is_rotr16() {
            return out_lo == in_hi && out_hi == in_lo;
        }

        // General case: verify decomposition and recombination
        let q_lo = witness[4];
        let r_lo = witness[5];
        let q_hi = witness[6];
        let r_hi = witness[7];

        let n = self.n as u64;
        let divisor = 1u64 << n;
        let shift = 16 - n;

        // Verify decomposition constraints
        if in_lo != q_lo * divisor + r_lo {
            return false;
        }
        if in_hi != q_hi * divisor + r_hi {
            return false;
        }

        // Verify recombination constraints
        if out_lo != (r_hi << shift) + q_lo {
            return false;
        }
        if out_hi != (r_lo << shift) + q_hi {
            return false;
        }

        // Verify range checks
        if !fits_in_bits(r_lo, n as u32) || !fits_in_bits(r_hi, n as u32) {
            return false;
        }
        if !fits_in_bits(q_lo, shift as u32) || !fits_in_bits(q_hi, shift as u32) {
            return false;
        }

        true
    }
}

/// Helper: Verify ROTR-n matches reference implementation
pub fn verify_rotr_correctness(n: u32, in_lo: u16, in_hi: u16) -> bool {
    let gadget = match Rotr2Limb::new(n) {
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
    let rotated_32 = input_32.rotate_right(n);

    // Extract output limbs from witness
    let out_lo = witness[2] as u16;
    let out_hi = witness[3] as u16;
    let output_32 = (out_lo as u32) | ((out_hi as u32) << 16);

    output_32 == rotated_32
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_rotr2_basic() {
        let gadget = Rotr2Limb::new(2).unwrap();
        let inputs = vec![0x1234, 0xABCD]; // in_lo, in_hi

        let witness = gadget.generate_witness(&inputs).unwrap();
        assert_eq!(witness.len(), 8);

        // Verify witness satisfies constraints
        assert!(gadget.verify_witness(&witness));

        // Verify correctness against reference
        assert!(verify_rotr_correctness(2, 0x1234, 0xABCD));
    }

    #[test]
    fn test_rotr16_limb_swap() {
        let gadget = Rotr2Limb::new(16).unwrap();
        let inputs = vec![0x1234, 0xABCD];

        let witness = gadget.generate_witness(&inputs).unwrap();
        assert_eq!(witness.len(), 4); // No auxiliary wires for ROTR16

        // out_lo should be in_hi, out_hi should be in_lo
        assert_eq!(witness[2], 0xABCD);
        assert_eq!(witness[3], 0x1234);

        assert!(gadget.verify_witness(&witness));
        assert!(verify_rotr_correctness(16, 0x1234, 0xABCD));
    }

    #[test]
    fn test_all_rotr_gadgets() {
        let rotations = vec![1, 2, 3, 6, 7, 9, 11, 13, 16];
        let test_value = 0xABCD1234_u32;
        let in_lo = (test_value & 0xFFFF) as u16;
        let in_hi = (test_value >> 16) as u16;

        for n in rotations {
            assert!(
                verify_rotr_correctness(n, in_lo, in_hi),
                "ROTR{} failed correctness check",
                n
            );
        }
    }

    #[test]
    fn test_rotr_sha256_constants() {
        // Test on SHA-256 initial hash values
        let h_values = [
            0x6A09E667_u32, 0xBB67AE85_u32, 0x3C6EF372_u32, 0xA54FF53A_u32,
            0x510E527F_u32, 0x9B05688C_u32, 0x1F83D9AB_u32, 0x5BE0CD19_u32,
        ];

        for &h in &h_values {
            let in_lo = (h & 0xFFFF) as u16;
            let in_hi = (h >> 16) as u16;

            // Test all rotations
            for &n in &[2, 6, 11, 13, 16] {
                assert!(
                    verify_rotr_correctness(n, in_lo, in_hi),
                    "ROTR{} failed on SHA-256 constant 0x{:08X}",
                    n,
                    h
                );
            }
        }
    }

    #[test]
    fn test_rotr_edge_cases() {
        // All zeros
        assert!(verify_rotr_correctness(2, 0x0000, 0x0000));

        // All ones (16-bit)
        assert!(verify_rotr_correctness(2, 0xFFFF, 0xFFFF));

        // Single bit patterns
        assert!(verify_rotr_correctness(2, 0x0001, 0x0000));
        assert!(verify_rotr_correctness(2, 0x0000, 0x8000));
    }

    #[test]
    fn test_invalid_rotation() {
        let result = Rotr2Limb::new(5);
        assert!(result.is_err());
        assert_eq!(result.unwrap_err(), "Unsupported rotation amount: 5");
    }

    #[test]
    fn test_invalid_inputs() {
        let gadget = Rotr2Limb::new(2).unwrap();

        // Wrong number of inputs
        let result = gadget.generate_witness(&[0x1234]);
        assert!(result.is_err());

        // Input too large (exceeds 16 bits)
        let result = gadget.generate_witness(&[0x10000, 0x1234]);
        assert!(result.is_err());
    }
}
