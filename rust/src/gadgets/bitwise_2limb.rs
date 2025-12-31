//! Bitwise operation witness generation for 2-limb representation
//!
//! This module implements witness generation for bitwise operations:
//! - XOR16: 16-bit XOR using 8-bit lookup tables
//! - AND16: 16-bit AND using 8-bit lookup tables
//! - NOT16: 16-bit NOT (simple bitwise complement)
//!
//! ## XOR16 / AND16 Constraint Pattern
//!
//! Given two 16-bit limbs a, b:
//!
//! 1. **Decompose into bytes:** a = a_lo + a_hi * 256, b = b_lo + b_hi * 256
//!    where a_lo, a_hi, b_lo, b_hi ∈ [0, 255]
//!
//! 2. **Lookup results:** out_lo = TABLE[a_lo, b_lo], out_hi = TABLE[a_hi, b_hi]
//!
//! 3. **Recombine:** out = out_lo + out_hi * 256
//!
//! Total wires: 9 (a, b, out, a_lo, a_hi, b_lo, b_hi, out_lo, out_hi)
//! Lookups: 4 (a_lo, a_hi, b_lo, b_hi range checks) + 2 (XOR/AND table lookups)

use super::{fits_in_bits, is_in_m31, Gadget};

/// XOR16 gadget for 16-bit XOR operation
pub struct Xor16 {}

impl Xor16 {
    /// Create a new XOR16 gadget
    pub fn new() -> Self {
        Self {}
    }
}

impl Gadget for Xor16 {
    fn num_inputs(&self) -> usize {
        2 // a, b
    }

    fn num_outputs(&self) -> usize {
        1 // out
    }

    fn num_wires(&self) -> usize {
        9 // a, b, out, a_lo, a_hi, b_lo, b_hi, out_lo, out_hi
    }

    fn generate_witness(&self, inputs: &[u64]) -> Result<Vec<u64>, String> {
        if inputs.len() != 2 {
            return Err(format!("Expected 2 inputs, got {}", inputs.len()));
        }

        let a = inputs[0];
        let b = inputs[1];

        // Validate inputs
        if !is_in_m31(a) || !is_in_m31(b) {
            return Err("Inputs must be in M31 field".to_string());
        }
        if !fits_in_bits(a, 16) || !fits_in_bits(b, 16) {
            return Err("Inputs must fit in 16 bits".to_string());
        }

        // Decompose into bytes
        let a_lo = a & 0xFF;
        let a_hi = (a >> 8) & 0xFF;
        let b_lo = b & 0xFF;
        let b_hi = (b >> 8) & 0xFF;

        // Compute XOR byte-wise
        let out_lo = a_lo ^ b_lo;
        let out_hi = a_hi ^ b_hi;

        // Recombine result
        let out = out_lo + (out_hi << 8);

        // Wire layout: [a, b, out, a_lo, a_hi, b_lo, b_hi, out_lo, out_hi]
        Ok(vec![a, b, out, a_lo, a_hi, b_lo, b_hi, out_lo, out_hi])
    }

    fn verify_witness(&self, witness: &[u64]) -> bool {
        if witness.len() != 9 {
            return false;
        }

        let a = witness[0];
        let b = witness[1];
        let out = witness[2];
        let a_lo = witness[3];
        let a_hi = witness[4];
        let b_lo = witness[5];
        let b_hi = witness[6];
        let out_lo = witness[7];
        let out_hi = witness[8];

        // Verify decomposition
        if a != a_lo + (a_hi << 8) {
            return false;
        }
        if b != b_lo + (b_hi << 8) {
            return false;
        }

        // Verify XOR computation
        if out_lo != (a_lo ^ b_lo) {
            return false;
        }
        if out_hi != (a_hi ^ b_hi) {
            return false;
        }

        // Verify recombination
        if out != out_lo + (out_hi << 8) {
            return false;
        }

        // Verify range checks (all bytes)
        if !fits_in_bits(a_lo, 8) || !fits_in_bits(a_hi, 8) {
            return false;
        }
        if !fits_in_bits(b_lo, 8) || !fits_in_bits(b_hi, 8) {
            return false;
        }
        if !fits_in_bits(out_lo, 8) || !fits_in_bits(out_hi, 8) {
            return false;
        }

        true
    }
}

/// AND16 gadget for 16-bit AND operation
pub struct And16 {}

impl And16 {
    /// Create a new AND16 gadget
    pub fn new() -> Self {
        Self {}
    }
}

impl Gadget for And16 {
    fn num_inputs(&self) -> usize {
        2 // a, b
    }

    fn num_outputs(&self) -> usize {
        1 // out
    }

    fn num_wires(&self) -> usize {
        9 // a, b, out, a_lo, a_hi, b_lo, b_hi, out_lo, out_hi
    }

    fn generate_witness(&self, inputs: &[u64]) -> Result<Vec<u64>, String> {
        if inputs.len() != 2 {
            return Err(format!("Expected 2 inputs, got {}", inputs.len()));
        }

        let a = inputs[0];
        let b = inputs[1];

        // Validate inputs
        if !is_in_m31(a) || !is_in_m31(b) {
            return Err("Inputs must be in M31 field".to_string());
        }
        if !fits_in_bits(a, 16) || !fits_in_bits(b, 16) {
            return Err("Inputs must fit in 16 bits".to_string());
        }

        // Decompose into bytes
        let a_lo = a & 0xFF;
        let a_hi = (a >> 8) & 0xFF;
        let b_lo = b & 0xFF;
        let b_hi = (b >> 8) & 0xFF;

        // Compute AND byte-wise
        let out_lo = a_lo & b_lo;
        let out_hi = a_hi & b_hi;

        // Recombine result
        let out = out_lo + (out_hi << 8);

        // Wire layout: [a, b, out, a_lo, a_hi, b_lo, b_hi, out_lo, out_hi]
        Ok(vec![a, b, out, a_lo, a_hi, b_lo, b_hi, out_lo, out_hi])
    }

    fn verify_witness(&self, witness: &[u64]) -> bool {
        if witness.len() != 9 {
            return false;
        }

        let a = witness[0];
        let b = witness[1];
        let out = witness[2];
        let a_lo = witness[3];
        let a_hi = witness[4];
        let b_lo = witness[5];
        let b_hi = witness[6];
        let out_lo = witness[7];
        let out_hi = witness[8];

        // Verify decomposition
        if a != a_lo + (a_hi << 8) {
            return false;
        }
        if b != b_lo + (b_hi << 8) {
            return false;
        }

        // Verify AND computation
        if out_lo != (a_lo & b_lo) {
            return false;
        }
        if out_hi != (a_hi & b_hi) {
            return false;
        }

        // Verify recombination
        if out != out_lo + (out_hi << 8) {
            return false;
        }

        // Verify range checks
        if !fits_in_bits(a_lo, 8) || !fits_in_bits(a_hi, 8) {
            return false;
        }
        if !fits_in_bits(b_lo, 8) || !fits_in_bits(b_hi, 8) {
            return false;
        }
        if !fits_in_bits(out_lo, 8) || !fits_in_bits(out_hi, 8) {
            return false;
        }

        true
    }
}

/// NOT16 gadget for 16-bit NOT operation
pub struct Not16 {}

impl Not16 {
    /// Create a new NOT16 gadget
    pub fn new() -> Self {
        Self {}
    }
}

impl Gadget for Not16 {
    fn num_inputs(&self) -> usize {
        1 // a
    }

    fn num_outputs(&self) -> usize {
        1 // out
    }

    fn num_wires(&self) -> usize {
        2 // a, out
    }

    fn generate_witness(&self, inputs: &[u64]) -> Result<Vec<u64>, String> {
        if inputs.len() != 1 {
            return Err(format!("Expected 1 input, got {}", inputs.len()));
        }

        let a = inputs[0];

        // Validate input
        if !is_in_m31(a) {
            return Err("Input must be in M31 field".to_string());
        }
        if !fits_in_bits(a, 16) {
            return Err("Input must fit in 16 bits".to_string());
        }

        // Compute NOT (16-bit complement)
        let out = (!a) & 0xFFFF;

        // Wire layout: [a, out]
        Ok(vec![a, out])
    }

    fn verify_witness(&self, witness: &[u64]) -> bool {
        if witness.len() != 2 {
            return false;
        }

        let a = witness[0];
        let out = witness[1];

        // Verify NOT computation
        out == ((!a) & 0xFFFF)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_xor16_basic() {
        let gadget = Xor16::new();
        let inputs = vec![0xF0F0, 0x0F0F];

        let witness = gadget.generate_witness(&inputs).unwrap();
        assert_eq!(witness.len(), 9);

        // Expected: 0xF0F0 XOR 0x0F0F = 0xFFFF
        assert_eq!(witness[2], 0xFFFF);

        assert!(gadget.verify_witness(&witness));
    }

    #[test]
    fn test_xor16_zeros() {
        let gadget = Xor16::new();
        let inputs = vec![0x0000, 0x0000];

        let witness = gadget.generate_witness(&inputs).unwrap();
        assert_eq!(witness[2], 0x0000);
        assert!(gadget.verify_witness(&witness));
    }

    #[test]
    fn test_xor16_self() {
        let gadget = Xor16::new();
        let inputs = vec![0xABCD, 0xABCD];

        let witness = gadget.generate_witness(&inputs).unwrap();
        assert_eq!(witness[2], 0x0000); // a XOR a = 0
        assert!(gadget.verify_witness(&witness));
    }

    #[test]
    fn test_and16_basic() {
        let gadget = And16::new();
        let inputs = vec![0xFF00, 0xF0F0];

        let witness = gadget.generate_witness(&inputs).unwrap();
        assert_eq!(witness.len(), 9);

        // Expected: 0xFF00 AND 0xF0F0 = 0xF000
        assert_eq!(witness[2], 0xF000);

        assert!(gadget.verify_witness(&witness));
    }

    #[test]
    fn test_and16_zeros() {
        let gadget = And16::new();
        let inputs = vec![0xFFFF, 0x0000];

        let witness = gadget.generate_witness(&inputs).unwrap();
        assert_eq!(witness[2], 0x0000);
        assert!(gadget.verify_witness(&witness));
    }

    #[test]
    fn test_and16_ones() {
        let gadget = And16::new();
        let inputs = vec![0xABCD, 0xFFFF];

        let witness = gadget.generate_witness(&inputs).unwrap();
        assert_eq!(witness[2], 0xABCD); // a AND all1s = a
        assert!(gadget.verify_witness(&witness));
    }

    #[test]
    fn test_not16_basic() {
        let gadget = Not16::new();
        let inputs = vec![0xF0F0];

        let witness = gadget.generate_witness(&inputs).unwrap();
        assert_eq!(witness.len(), 2);

        // Expected: NOT 0xF0F0 = 0x0F0F (16-bit)
        assert_eq!(witness[1], 0x0F0F);

        assert!(gadget.verify_witness(&witness));
    }

    #[test]
    fn test_not16_zeros() {
        let gadget = Not16::new();
        let inputs = vec![0x0000];

        let witness = gadget.generate_witness(&inputs).unwrap();
        assert_eq!(witness[1], 0xFFFF);
        assert!(gadget.verify_witness(&witness));
    }

    #[test]
    fn test_not16_ones() {
        let gadget = Not16::new();
        let inputs = vec![0xFFFF];

        let witness = gadget.generate_witness(&inputs).unwrap();
        assert_eq!(witness[1], 0x0000);
        assert!(gadget.verify_witness(&witness));
    }

    #[test]
    fn test_bitwise_byte_decomposition() {
        let gadget = Xor16::new();
        let inputs = vec![0xABCD, 0x1234];

        let witness = gadget.generate_witness(&inputs).unwrap();

        // Verify byte decomposition
        let a_lo = witness[3];
        let a_hi = witness[4];
        assert_eq!(a_lo, 0xCD);
        assert_eq!(a_hi, 0xAB);

        let b_lo = witness[5];
        let b_hi = witness[6];
        assert_eq!(b_lo, 0x34);
        assert_eq!(b_hi, 0x12);
    }
}
