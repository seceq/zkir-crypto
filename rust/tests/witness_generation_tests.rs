//! Integration tests for witness generation
//!
//! This test suite validates that witness generation works correctly
//! for all primitive gadgets and integrates properly with the constraint
//! verification system.

use zkir_crypto::gadgets::{
    bitwise_2limb::{And16, Not16, Xor16},
    normalize_2limb::{normalize_word32, Normalize2Limb},
    rotr_2limb::Rotr2Limb,
    Gadget,
};
use zkir_crypto::limb_types::Word32_2Limb;

// ============================================================================
// Integration Tests: ROTR + Bitwise Operations
// ============================================================================

#[cfg(test)]
mod rotr_integration {
    use super::*;

    #[test]
    fn test_rotr_then_xor() {
        // Simulate Σ0 component: ROTR2(a) XOR ROTR13(a)
        let input_32 = 0x6A09E667_u32; // SHA-256 H[0]
        let in_lo = (input_32 & 0xFFFF) as u64;
        let in_hi = (input_32 >> 16) as u64;

        // ROTR2
        let rotr2 = Rotr2Limb::new(2).unwrap();
        let rotr2_witness = rotr2.generate_witness(&[in_lo, in_hi]).unwrap();
        let rotr2_lo = rotr2_witness[2];
        let rotr2_hi = rotr2_witness[3];

        // ROTR13
        let rotr13 = Rotr2Limb::new(13).unwrap();
        let rotr13_witness = rotr13.generate_witness(&[in_lo, in_hi]).unwrap();
        let rotr13_lo = rotr13_witness[2];
        let rotr13_hi = rotr13_witness[3];

        // XOR the low limbs
        let xor = Xor16::new();
        let xor_lo_witness = xor.generate_witness(&[rotr2_lo, rotr13_lo]).unwrap();
        let result_lo = xor_lo_witness[2];

        // XOR the high limbs
        let xor_hi_witness = xor.generate_witness(&[rotr2_hi, rotr13_hi]).unwrap();
        let result_hi = xor_hi_witness[2];

        // Verify against reference
        let rotr2_32 = input_32.rotate_right(2);
        let rotr13_32 = input_32.rotate_right(13);
        let expected_32 = rotr2_32 ^ rotr13_32;

        let result_32 = (result_lo as u32) | ((result_hi as u32) << 16);
        assert_eq!(result_32, expected_32);
    }

    #[test]
    fn test_rotr16_composition() {
        // Test: ROTR22 = ROTR16 + ROTR6
        let input_32 = 0xABCD1234_u32;
        let in_lo = (input_32 & 0xFFFF) as u64;
        let in_hi = (input_32 >> 16) as u64;

        // ROTR16 (limb swap)
        let rotr16 = Rotr2Limb::new(16).unwrap();
        let rotr16_witness = rotr16.generate_witness(&[in_lo, in_hi]).unwrap();
        assert_eq!(rotr16_witness.len(), 4); // Only 4 wires for ROTR16

        let swap_lo = rotr16_witness[2];
        let swap_hi = rotr16_witness[3];

        // ROTR6 on swapped limbs
        let rotr6 = Rotr2Limb::new(6).unwrap();
        let rotr6_witness = rotr6.generate_witness(&[swap_lo, swap_hi]).unwrap();
        let final_lo = rotr6_witness[2];
        let final_hi = rotr6_witness[3];

        // Verify against ROTR22
        let rotr22_direct = input_32.rotate_right(22);
        let result_32 = (final_lo as u32) | ((final_hi as u32) << 16);
        assert_eq!(result_32, rotr22_direct);
    }

    #[test]
    fn test_all_sha256_rotations() {
        // Test all rotations used in SHA-256 on H[0]
        let h0 = 0x6A09E667_u32;
        let in_lo = (h0 & 0xFFFF) as u64;
        let in_hi = (h0 >> 16) as u64;

        // Rotations for Σ0: 2, 13, 22
        let rotations = vec![2, 13, 22];

        for &n in &rotations {
            let rotr = if n == 22 {
                // ROTR22 = ROTR16 + ROTR6
                let rotr16 = Rotr2Limb::new(16).unwrap();
                let w16 = rotr16.generate_witness(&[in_lo, in_hi]).unwrap();
                let rotr6 = Rotr2Limb::new(6).unwrap();
                let w6 = rotr6.generate_witness(&[w16[2], w16[3]]).unwrap();
                (w6[2] as u32) | ((w6[3] as u32) << 16)
            } else {
                let gadget = Rotr2Limb::new(n).unwrap();
                let witness = gadget.generate_witness(&[in_lo, in_hi]).unwrap();
                (witness[2] as u32) | ((witness[3] as u32) << 16)
            };

            let expected = h0.rotate_right(n);
            assert_eq!(rotr, expected, "ROTR{} failed on H[0]", n);
        }
    }
}

// ============================================================================
// Integration Tests: Bitwise Operations
// ============================================================================

#[cfg(test)]
mod bitwise_integration {
    use super::*;

    #[test]
    fn test_ch_function_witness() {
        // Ch(e, f, g) = (e AND f) XOR (NOT e AND g)
        let e = 0xF0F0_u64;
        let f = 0xAAAA_u64;
        let g = 0x5555_u64;

        // e AND f
        let and1 = And16::new();
        let w1 = and1.generate_witness(&[e, f]).unwrap();
        let e_and_f = w1[2];

        // NOT e
        let not = Not16::new();
        let w_not = not.generate_witness(&[e]).unwrap();
        let not_e = w_not[1];

        // NOT e AND g
        let and2 = And16::new();
        let w2 = and2.generate_witness(&[not_e, g]).unwrap();
        let not_e_and_g = w2[2];

        // Final XOR
        let xor = Xor16::new();
        let w_xor = xor.generate_witness(&[e_and_f, not_e_and_g]).unwrap();
        let result = w_xor[2];

        // Verify against reference
        let expected = (e & f) ^ ((!e & 0xFFFF) & g);
        assert_eq!(result, expected);
    }

    #[test]
    fn test_maj_function_witness() {
        // Maj(a, b, c) = (a AND b) XOR (a AND c) XOR (b AND c)
        let a = 0xFF00_u64;
        let b = 0xF0F0_u64;
        let c = 0xAAAA_u64;

        let and_gadget = And16::new();
        let xor_gadget = Xor16::new();

        // a AND b
        let w1 = and_gadget.generate_witness(&[a, b]).unwrap();
        let a_and_b = w1[2];

        // a AND c
        let w2 = and_gadget.generate_witness(&[a, c]).unwrap();
        let a_and_c = w2[2];

        // b AND c
        let w3 = and_gadget.generate_witness(&[b, c]).unwrap();
        let b_and_c = w3[2];

        // (a AND b) XOR (a AND c)
        let w4 = xor_gadget.generate_witness(&[a_and_b, a_and_c]).unwrap();
        let temp = w4[2];

        // temp XOR (b AND c)
        let w5 = xor_gadget.generate_witness(&[temp, b_and_c]).unwrap();
        let result = w5[2];

        // Verify against reference
        let expected = (a & b) ^ (a & c) ^ (b & c);
        assert_eq!(result, expected);
    }

    #[test]
    fn test_bitwise_properties() {
        let xor = Xor16::new();
        let and = And16::new();

        // Test XOR properties
        let a = 0x1234_u64;
        let b = 0x5678_u64;

        // Commutativity: a XOR b = b XOR a
        let w1 = xor.generate_witness(&[a, b]).unwrap();
        let w2 = xor.generate_witness(&[b, a]).unwrap();
        assert_eq!(w1[2], w2[2]);

        // Identity: a XOR 0 = a
        let w3 = xor.generate_witness(&[a, 0]).unwrap();
        assert_eq!(w3[2], a);

        // Self-inverse: a XOR a = 0
        let w4 = xor.generate_witness(&[a, a]).unwrap();
        assert_eq!(w4[2], 0);

        // Test AND properties
        // Commutativity: a AND b = b AND a
        let w5 = and.generate_witness(&[a, b]).unwrap();
        let w6 = and.generate_witness(&[b, a]).unwrap();
        assert_eq!(w5[2], w6[2]);

        // Identity: a AND 0xFFFF = a
        let w7 = and.generate_witness(&[a, 0xFFFF]).unwrap();
        assert_eq!(w7[2], a);

        // Zero: a AND 0 = 0
        let w8 = and.generate_witness(&[a, 0]).unwrap();
        assert_eq!(w8[2], 0);
    }
}

// ============================================================================
// Integration Tests: Normalization
// ============================================================================

#[cfg(test)]
mod normalization_integration {
    use super::*;

    #[test]
    fn test_addition_normalization_pipeline() {
        // Simulate: a + b + c where all are max 16-bit
        let a = 0xFFFF_u64;
        let b = 0xFFFF_u64;
        let c = 0xFFFF_u64;

        // First addition (no normalization needed yet)
        let sum1 = a + b; // 0x1FFFE (17 bits)

        // Normalize after first addition
        let (norm1_lo, norm1_hi) = normalize_word32(sum1, 0).unwrap();
        assert_eq!(norm1_lo, 0xFFFE);
        assert_eq!(norm1_hi, 1);

        // Second addition
        let sum2_lo = norm1_lo + c; // 0x1FFFD (17 bits)
        let sum2_hi = norm1_hi; // Still 1

        // Normalize after second addition
        let (final_lo, final_hi) = normalize_word32(sum2_lo, sum2_hi).unwrap();
        assert_eq!(final_lo, 0xFFFD);
        assert_eq!(final_hi, 2); // 1 + carry from low

        // Verify total: 3 * 0xFFFF = 0x2FFFD
        let total = (final_lo as u32) | ((final_hi as u32) << 16);
        assert_eq!(total, 0x0002FFFD);
        assert_eq!(total, 3 * 0xFFFF);
    }

    #[test]
    fn test_normalization_constraint_verification() {
        let gadget = Normalize2Limb::new();

        // Test various unnormalized values
        let test_cases = vec![
            (0x0FFFF, 0x0000), // Small carry
            (0x1FFFF, 0x0000), // 1-bit carry
            (0x2FFFF, 0x0000), // 2-bit carry
            (0xABCDE, 0x1234), // Random values
        ];

        for &(lo_unnorm, hi_unnorm) in &test_cases {
            let witness = gadget.generate_witness(&[lo_unnorm, hi_unnorm]).unwrap();

            // Verify witness satisfies constraints
            assert!(
                gadget.verify_witness(&witness),
                "Constraint verification failed for lo={:x}, hi={:x}",
                lo_unnorm,
                hi_unnorm
            );

            // Verify normalization correctness
            let lo_norm = witness[2];
            let hi_norm = witness[3];
            let carry = witness[4];

            assert!(lo_norm < 0x10000, "Normalized low limb should be 16-bit");
            assert!(carry < 0x4000, "Carry should be 14-bit");
            assert_eq!(
                lo_unnorm,
                lo_norm + (carry << 16),
                "Decomposition incorrect"
            );
            assert_eq!(hi_norm, hi_unnorm + carry, "High limb update incorrect");
        }
    }

    #[test]
    fn test_headroom_accumulation() {
        // Test that we can accumulate many additions before normalization
        let mut accumulator = 0_u64;

        // Add max 16-bit value many times
        for _ in 0..100 {
            accumulator += 0xFFFF;
        }

        // Should still be within 30-bit headroom
        assert!(accumulator < (1 << 30));

        // Normalize
        let (lo_norm, hi_norm) = normalize_word32(accumulator, 0).unwrap();

        // Verify result
        let result = (lo_norm as u32) | ((hi_norm as u32) << 16);
        assert_eq!(result, (100 * 0xFFFF) & 0xFFFFFFFF);
    }
}

// ============================================================================
// End-to-End Integration Tests
// ============================================================================

#[cfg(test)]
mod e2e_integration {
    use super::*;

    #[test]
    fn test_sigma0_partial_computation() {
        // Partial Σ0 = ROTR2 XOR ROTR13 (without ROTR22)
        let a = 0x6A09E667_u32;
        let in_lo = (a & 0xFFFF) as u64;
        let in_hi = (a >> 16) as u64;

        // ROTR2
        let rotr2 = Rotr2Limb::new(2).unwrap();
        let w2 = rotr2.generate_witness(&[in_lo, in_hi]).unwrap();
        assert!(rotr2.verify_witness(&w2));

        // ROTR13
        let rotr13 = Rotr2Limb::new(13).unwrap();
        let w13 = rotr13.generate_witness(&[in_lo, in_hi]).unwrap();
        assert!(rotr13.verify_witness(&w13));

        // XOR low limbs
        let xor = Xor16::new();
        let w_xor_lo = xor.generate_witness(&[w2[2], w13[2]]).unwrap();
        assert!(xor.verify_witness(&w_xor_lo));

        // XOR high limbs
        let w_xor_hi = xor.generate_witness(&[w2[3], w13[3]]).unwrap();
        assert!(xor.verify_witness(&w_xor_hi));

        // Reconstruct and verify
        let result = (w_xor_lo[2] as u32) | ((w_xor_hi[2] as u32) << 16);
        let expected = a.rotate_right(2) ^ a.rotate_right(13);
        assert_eq!(result, expected);
    }

    #[test]
    fn test_t1_partial_computation() {
        // Partial T1 = h + Σ1(e) (without Ch, K, W)
        // Just test addition and normalization

        let h = 0x5BE0_u64; // Low 16 bits of H[7]
        let sigma1_e = 0xABCD_u64; // Some Σ1 result

        // Add (no normalization needed for 16-bit + 16-bit)
        let sum = h + sigma1_e;

        if sum >= 0x10000 {
            // Need normalization
            let (lo_norm, hi_norm) = normalize_word32(sum, 0).unwrap();
            assert!(lo_norm < 0x10000);
            assert_eq!(sum, lo_norm + (hi_norm << 16));
        } else {
            // No normalization needed
            assert_eq!(sum, h + sigma1_e);
        }
    }

    #[test]
    fn test_all_gadgets_witness_verification() {
        // Verify all gadget types can generate and verify witnesses

        // ROTR gadgets
        for &n in &[1, 2, 3, 6, 7, 9, 11, 13, 16] {
            let rotr = Rotr2Limb::new(n).unwrap();
            let witness = rotr.generate_witness(&[0x1234, 0xABCD]).unwrap();
            assert!(
                rotr.verify_witness(&witness),
                "ROTR{} witness verification failed",
                n
            );
        }

        // Bitwise gadgets
        let xor = Xor16::new();
        let w_xor = xor.generate_witness(&[0x1234, 0x5678]).unwrap();
        assert!(xor.verify_witness(&w_xor));

        let and = And16::new();
        let w_and = and.generate_witness(&[0x1234, 0x5678]).unwrap();
        assert!(and.verify_witness(&w_and));

        let not = Not16::new();
        let w_not = not.generate_witness(&[0x1234]).unwrap();
        assert!(not.verify_witness(&w_not));

        // Normalization gadget
        let norm = Normalize2Limb::new();
        let w_norm = norm.generate_witness(&[0x1ABCD, 0x5000]).unwrap();
        assert!(norm.verify_witness(&w_norm));
    }

    #[test]
    fn test_witness_wire_counts() {
        // Verify all gadgets have correct wire counts

        // ROTR-n (n != 16) should have 8 wires
        for &n in &[1, 2, 3, 6, 7, 9, 11, 13] {
            let rotr = Rotr2Limb::new(n).unwrap();
            assert_eq!(rotr.num_wires(), 8, "ROTR{} should have 8 wires", n);
        }

        // ROTR16 should have only 4 wires
        let rotr16 = Rotr2Limb::new(16).unwrap();
        assert_eq!(rotr16.num_wires(), 4);

        // Bitwise gadgets should have 9 wires (except NOT16)
        assert_eq!(Xor16::new().num_wires(), 9);
        assert_eq!(And16::new().num_wires(), 9);
        assert_eq!(Not16::new().num_wires(), 2);

        // Normalization should have 5 wires
        assert_eq!(Normalize2Limb::new().num_wires(), 5);
    }
}

// ============================================================================
// Performance and Stress Tests
// ============================================================================

#[cfg(test)]
mod stress_tests {
    use super::*;

    #[test]
    fn test_many_sequential_operations() {
        // Simulate many sequential XOR operations
        let mut current = 0x1234_u64;
        let xor = Xor16::new();

        for i in 0..100 {
            let witness = xor.generate_witness(&[current, i]).unwrap();
            assert!(xor.verify_witness(&witness));
            current = witness[2];
        }

        // Result should be deterministic
        let mut verify = 0x1234_u64;
        for i in 0..100 {
            verify = verify ^ i;
        }
        assert_eq!(current, verify & 0xFFFF);
    }

    #[test]
    fn test_normalization_stress() {
        // Test normalization with many accumulated additions
        let mut lo = 0_u64;
        let mut hi = 0_u64;

        // Accumulate 1000 additions
        for _ in 0..1000 {
            lo += 0xFFFF;
        }

        // Normalize
        let (lo_norm, hi_norm) = normalize_word32(lo, hi).unwrap();

        // Verify
        assert!(lo_norm < 0x10000);
        let total = (lo_norm as u32) | ((hi_norm as u32) << 16);
        assert_eq!(total, (1000 * 0xFFFF) & 0xFFFFFFFF);
    }
}
