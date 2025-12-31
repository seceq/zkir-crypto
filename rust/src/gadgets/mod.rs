//! Gadget witness generation for SHA-256 2-limb implementation
//!
//! This module provides witness generation functions for all gadgets
//! in the SHA-256 2×16-bit limb decomposition over Mersenne31 field.
//!
//! Each gadget follows the pattern:
//! - Inputs are provided as field elements (u64 in [0, 2^31-1])
//! - Witness values are computed according to the gadget specification
//! - Output witness includes all intermediate values needed for constraints

pub mod rotr_2limb;
pub mod shr_2limb;
pub mod bitwise_2limb;
pub mod normalize_2limb;
pub mod sha256_2limb;

/// Mersenne31 field modulus: 2^31 - 1
pub const M31_MODULUS: u64 = (1 << 31) - 1;

/// Trait for gadgets that generate witnesses
pub trait Gadget {
    /// Number of input wires
    fn num_inputs(&self) -> usize;

    /// Number of output wires
    fn num_outputs(&self) -> usize;

    /// Number of witness wires (total = inputs + outputs + auxiliary)
    fn num_wires(&self) -> usize;

    /// Generate witness values from inputs
    /// Returns all wire values: [inputs, outputs, auxiliary]
    fn generate_witness(&self, inputs: &[u64]) -> Result<Vec<u64>, String>;

    /// Verify that witness satisfies constraints (for testing)
    fn verify_witness(&self, witness: &[u64]) -> bool;
}

/// Helper: Reduce a value modulo M31
#[inline]
pub fn reduce_m31(value: u64) -> u64 {
    let reduced = value % M31_MODULUS;
    // Handle the case where value % (2^31 - 1) might equal 2^31 - 1
    if reduced == M31_MODULUS {
        0
    } else {
        reduced
    }
}

/// Helper: Check if a value is in M31 field
#[inline]
pub fn is_in_m31(value: u64) -> bool {
    value < M31_MODULUS
}

/// Helper: Check if a value fits in n bits
#[inline]
pub fn fits_in_bits(value: u64, n: u32) -> bool {
    if n >= 64 {
        true
    } else {
        value < (1u64 << n)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_m31_modulus() {
        assert_eq!(M31_MODULUS, 2147483647);
        assert_eq!(M31_MODULUS, (1u64 << 31) - 1);
    }

    #[test]
    fn test_reduce_m31() {
        assert_eq!(reduce_m31(0), 0);
        assert_eq!(reduce_m31(100), 100);
        assert_eq!(reduce_m31(M31_MODULUS - 1), M31_MODULUS - 1);
        assert_eq!(reduce_m31(M31_MODULUS), 0);
        assert_eq!(reduce_m31(M31_MODULUS + 1), 1);
        assert_eq!(reduce_m31(2 * M31_MODULUS), 0);
    }

    #[test]
    fn test_is_in_m31() {
        assert!(is_in_m31(0));
        assert!(is_in_m31(65535)); // 16-bit max
        assert!(is_in_m31(M31_MODULUS - 1));
        assert!(!is_in_m31(M31_MODULUS));
        assert!(!is_in_m31(M31_MODULUS + 1));
        assert!(!is_in_m31(u32::MAX as u64));
    }

    #[test]
    fn test_fits_in_bits() {
        assert!(fits_in_bits(0, 1));
        assert!(fits_in_bits(1, 1));
        assert!(!fits_in_bits(2, 1));

        assert!(fits_in_bits(255, 8));
        assert!(!fits_in_bits(256, 8));

        assert!(fits_in_bits(65535, 16));
        assert!(!fits_in_bits(65536, 16));
    }
}
