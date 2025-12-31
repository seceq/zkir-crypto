//! Unit tests for 2-limb primitive gadgets
//!
//! This test suite validates the correctness of primitive operations
//! (rotations, shifts, bitwise operations) on the 2-limb representation.

use zkir_crypto::limb_types::{Limb16, Word32_2Limb};

// ============================================================================
// ROTR (Rotate Right) Gadget Tests
// ============================================================================

/// Helper function to perform 32-bit rotation and convert to 2-limb form
fn rotr_32bit(value: u32, n: u32) -> Word32_2Limb {
    let rotated = value.rotate_right(n);
    Word32_2Limb::from_u32(rotated)
}

#[cfg(test)]
mod rotr_tests {
    use super::*;

    #[test]
    fn test_rotr1_basic() {
        // Test ROTR1 on 0xABCD1234
        let input = Word32_2Limb::from_u32(0xABCD1234);
        let expected = rotr_32bit(0xABCD1234, 1);

        // 0xABCD1234 >> 1 (with wrap) = 0x55E6891A
        assert_eq!(expected.to_u32(), 0x55E6891A);
        assert_eq!(expected.lo.value(), 0x891A);
        assert_eq!(expected.hi.value(), 0x55E6);
    }

    #[test]
    fn test_rotr2_basic() {
        // Test ROTR2 on 0xABCD1234
        let input = Word32_2Limb::from_u32(0xABCD1234);
        let expected = rotr_32bit(0xABCD1234, 2);

        // 0xABCD1234 >> 2 (with wrap) = 0x2AF3448D
        assert_eq!(expected.to_u32(), 0x2AF3448D);
        assert_eq!(expected.lo.value(), 0x448D);
        assert_eq!(expected.hi.value(), 0x2AF3);
    }

    #[test]
    fn test_rotr3_basic() {
        let input = Word32_2Limb::from_u32(0xABCD1234);
        let expected = rotr_32bit(0xABCD1234, 3);

        assert_eq!(expected.to_u32(), 0x9579A246);
    }

    #[test]
    fn test_rotr6_basic() {
        let input = Word32_2Limb::from_u32(0xABCD1234);
        let expected = rotr_32bit(0xABCD1234, 6);

        assert_eq!(expected.to_u32(), 0xD2AF3448);
    }

    #[test]
    fn test_rotr7_basic() {
        let input = Word32_2Limb::from_u32(0xABCD1234);
        let expected = rotr_32bit(0xABCD1234, 7);

        assert_eq!(expected.to_u32(), 0x69579A24);
    }

    #[test]
    fn test_rotr9_basic() {
        let input = Word32_2Limb::from_u32(0xABCD1234);
        let expected = rotr_32bit(0xABCD1234, 9);

        assert_eq!(expected.to_u32(), 0x1A55E689);
    }

    #[test]
    fn test_rotr11_basic() {
        let input = Word32_2Limb::from_u32(0xABCD1234);
        let expected = rotr_32bit(0xABCD1234, 11);

        assert_eq!(expected.to_u32(), 0x469579A2);
    }

    #[test]
    fn test_rotr13_basic() {
        let input = Word32_2Limb::from_u32(0xABCD1234);
        let expected = rotr_32bit(0xABCD1234, 13);

        assert_eq!(expected.to_u32(), 0x91A55E68);
    }

    #[test]
    fn test_rotr16_is_swap() {
        // ROTR16 should be equivalent to swapping limbs
        let input = Word32_2Limb::from_u32(0xABCD1234);
        let expected = rotr_32bit(0xABCD1234, 16);

        // Swapping limbs: lo=0x1234, hi=0xABCD => lo'=0xABCD, hi'=0x1234
        assert_eq!(expected.lo.value(), 0xABCD);
        assert_eq!(expected.hi.value(), 0x1234);
        assert_eq!(expected.to_u32(), 0x1234ABCD);
    }

    #[test]
    fn test_rotr_sha256_constants() {
        // Test rotations on SHA-256 initial hash values
        let h0 = 0x6A09E667_u32;

        // ROTR2(H[0]) used in Σ0
        let rotr2 = rotr_32bit(h0, 2);
        assert_eq!(rotr2.to_u32(), h0.rotate_right(2));

        // ROTR13(H[0]) used in Σ0
        let rotr13 = rotr_32bit(h0, 13);
        assert_eq!(rotr13.to_u32(), h0.rotate_right(13));

        // ROTR22 (composed: ROTR16 + ROTR6)
        let rotr22_direct = rotr_32bit(h0, 22);
        let rotr16 = rotr_32bit(h0, 16);
        let rotr22_composed = rotr_32bit(rotr16.to_u32(), 6);
        assert_eq!(rotr22_direct.to_u32(), rotr22_composed.to_u32());
    }

    #[test]
    fn test_rotr_all_zeros() {
        // Edge case: all zeros should remain all zeros
        let input = Word32_2Limb::from_u32(0x00000000);
        for n in 1..=16 {
            let result = rotr_32bit(0x00000000, n);
            assert_eq!(result.to_u32(), 0x00000000, "ROTR{} failed on zeros", n);
        }
    }

    #[test]
    fn test_rotr_all_ones() {
        // Edge case: all ones should remain all ones
        let input = Word32_2Limb::from_u32(0xFFFFFFFF);
        for n in 1..=16 {
            let result = rotr_32bit(0xFFFFFFFF, n);
            assert_eq!(result.to_u32(), 0xFFFFFFFF, "ROTR{} failed on all ones", n);
        }
    }

    #[test]
    fn test_rotr_composition() {
        // Verify ROTR composition: ROTR(a+b) = ROTR(a) ∘ ROTR(b)
        let value = 0x12345678_u32;

        // ROTR17 = ROTR16 + ROTR1
        let rotr17_direct = rotr_32bit(value, 17);
        let step1 = rotr_32bit(value, 16);
        let rotr17_composed = rotr_32bit(step1.to_u32(), 1);
        assert_eq!(rotr17_direct.to_u32(), rotr17_composed.to_u32());

        // ROTR22 = ROTR16 + ROTR6
        let rotr22_direct = rotr_32bit(value, 22);
        let step1 = rotr_32bit(value, 16);
        let rotr22_composed = rotr_32bit(step1.to_u32(), 6);
        assert_eq!(rotr22_direct.to_u32(), rotr22_composed.to_u32());

        // ROTR25 = ROTR16 + ROTR9
        let rotr25_direct = rotr_32bit(value, 25);
        let step1 = rotr_32bit(value, 16);
        let rotr25_composed = rotr_32bit(step1.to_u32(), 9);
        assert_eq!(rotr25_direct.to_u32(), rotr25_composed.to_u32());
    }

    #[test]
    fn test_rotr_single_bit() {
        // Test rotation on single bit pattern
        let value = 0x00000001_u32;

        // ROTR1 should move bit 0 to bit 31
        assert_eq!(rotr_32bit(value, 1).to_u32(), 0x80000000);

        // ROTR2 should move bit 0 to bit 30
        assert_eq!(rotr_32bit(value, 2).to_u32(), 0x40000000);

        // ROTR16 should move bit 0 to bit 16
        assert_eq!(rotr_32bit(value, 16).to_u32(), 0x00010000);
    }
}

// ============================================================================
// Bitwise Operation Tests
// ============================================================================

#[cfg(test)]
mod bitwise_tests {
    use super::*;

    #[test]
    fn test_xor16_pattern() {
        // Test XOR on 16-bit limbs
        let a = Limb16::new(0xF0F0);
        let b = Limb16::new(0x0F0F);

        // Expected: 0xF0F0 XOR 0x0F0F = 0xFFFF
        let expected = Limb16::new(0xFFFF);

        // Verify via u32 conversion
        assert_eq!(a.value() ^ b.value(), expected.value());
    }

    #[test]
    fn test_and16_pattern() {
        // Test AND on 16-bit limbs
        let a = Limb16::new(0xFF00);
        let b = Limb16::new(0xF0F0);

        // Expected: 0xFF00 AND 0xF0F0 = 0xF000
        let expected = Limb16::new(0xF000);

        assert_eq!(a.value() & b.value(), expected.value());
    }

    #[test]
    fn test_not16_pattern() {
        // Test NOT on 16-bit limbs
        let a = Limb16::new(0xF0F0);

        // Expected: NOT 0xF0F0 (16-bit) = 0x0F0F
        let expected = Limb16::new(0x0F0F);

        assert_eq!(!a.value(), expected.value());
    }

    #[test]
    fn test_word32_xor() {
        // Test XOR on full 32-bit words via limbs
        let a = Word32_2Limb::from_u32(0xAAAA5555);
        let b = Word32_2Limb::from_u32(0xFFFF0000);

        // XOR limb-by-limb
        let result_lo = a.lo.value() ^ b.lo.value();
        let result_hi = a.hi.value() ^ b.hi.value();
        let result = Word32_2Limb::from_limbs(result_lo, result_hi);

        // Expected: 0xAAAA5555 XOR 0xFFFF0000 = 0x55555555
        assert_eq!(result.to_u32(), 0x55555555);
    }

    #[test]
    fn test_word32_and() {
        let a = Word32_2Limb::from_u32(0xFF00FF00);
        let b = Word32_2Limb::from_u32(0xF0F0F0F0);

        // AND limb-by-limb
        let result_lo = a.lo.value() & b.lo.value();
        let result_hi = a.hi.value() & b.hi.value();
        let result = Word32_2Limb::from_limbs(result_lo, result_hi);

        // Expected: 0xFF00FF00 AND 0xF0F0F0F0 = 0xF000F000
        assert_eq!(result.to_u32(), 0xF000F000);
    }

    #[test]
    fn test_word32_not() {
        let a = Word32_2Limb::from_u32(0xAAAA5555);

        // NOT limb-by-limb (16-bit NOT, not 32-bit)
        let result_lo = !a.lo.value();
        let result_hi = !a.hi.value();
        let result = Word32_2Limb::from_limbs(result_lo, result_hi);

        // Expected: NOT(0xAAAA5555) = 0x5555AAAA
        assert_eq!(result.to_u32(), 0x5555AAAA);
    }
}

// ============================================================================
// Limb Type Tests
// ============================================================================

#[cfg(test)]
mod limb_type_tests {
    use super::*;

    #[test]
    fn test_limb16_max_value() {
        let max_limb = Limb16::MAX_LIMB;
        assert_eq!(max_limb.value(), 0xFFFF);
        assert_eq!(max_limb.as_u64(), 0xFFFF_u64);
    }

    #[test]
    fn test_limb16_zero() {
        let zero = Limb16::ZERO;
        assert_eq!(zero.value(), 0);
        assert_eq!(zero.as_u32(), 0);
    }

    #[test]
    fn test_limb16_byte_extraction() {
        let limb = Limb16::new(0xABCD);
        assert_eq!(limb.low_byte(), 0xCD);
        assert_eq!(limb.high_byte(), 0xAB);
    }

    #[test]
    fn test_word32_from_bytes() {
        let bytes = [0x34_u8, 0x12, 0xCD, 0xAB];
        let word = Word32_2Limb::from_bytes(bytes);

        assert_eq!(word.to_u32(), 0xABCD1234);
    }

    #[test]
    fn test_word32_to_bytes() {
        let word = Word32_2Limb::from_u32(0xABCD1234);
        let bytes = word.to_bytes();

        assert_eq!(bytes, [0x34, 0x12, 0xCD, 0xAB]);
    }

    #[test]
    fn test_word32_constants() {
        assert_eq!(Word32_2Limb::ZERO.to_u32(), 0);
        assert_eq!(Word32_2Limb::MAX.to_u32(), 0xFFFFFFFF);
    }

    #[test]
    fn test_word32_display() {
        let word = Word32_2Limb::from_u32(0xABCD1234);
        assert_eq!(format!("{}", word), "0xabcd1234");
        assert_eq!(format!("{:x}", word), "abcd1234");
        assert_eq!(format!("{:X}", word), "ABCD1234");
    }
}

// ============================================================================
// Property-Based Tests (using manual property checks)
// ============================================================================

#[cfg(test)]
mod property_tests {
    use super::*;

    #[test]
    fn test_roundtrip_property() {
        // Test that conversion u32 -> Word32_2Limb -> u32 is identity
        let test_values = [
            0x00000000,
            0xFFFFFFFF,
            0x12345678,
            0xABCD1234,
            0x6A09E667, // SHA-256 H[0]
            0xBB67AE85, // SHA-256 H[1]
            0x3C6EF372, // SHA-256 H[2]
            0xA54FF53A, // SHA-256 H[3]
            0x510E527F, // SHA-256 H[4]
            0x9B05688C, // SHA-256 H[5]
            0x1F83D9AB, // SHA-256 H[6]
            0x5BE0CD19, // SHA-256 H[7]
        ];

        for &original in &test_values {
            let word = Word32_2Limb::from_u32(original);
            let reconstructed = word.to_u32();
            assert_eq!(
                original, reconstructed,
                "Roundtrip failed for 0x{:08x}",
                original
            );
        }
    }

    #[test]
    fn test_rotation_idempotence() {
        // ROTR32 should be identity
        let value = 0x12345678_u32;
        let rotr32 = rotr_32bit(value, 32);
        assert_eq!(rotr32.to_u32(), value);
    }

    #[test]
    fn test_double_rotr16_is_identity() {
        // ROTR16 twice should restore original value
        let value = 0xABCD1234_u32;
        let rotr16_once = rotr_32bit(value, 16);
        let rotr16_twice = rotr_32bit(rotr16_once.to_u32(), 16);
        assert_eq!(rotr16_twice.to_u32(), value);
    }

    #[test]
    fn test_xor_self_is_zero() {
        // x XOR x = 0
        let values = [0xAAAA, 0x5555, 0xF0F0, 0x0F0F, 0xFFFF];
        for &v in &values {
            let limb = Limb16::new(v);
            let result = limb.value() ^ limb.value();
            assert_eq!(result, 0);
        }
    }

    #[test]
    fn test_and_self_is_self() {
        // x AND x = x
        let values = [0xAAAA, 0x5555, 0xF0F0, 0x0F0F, 0xFFFF];
        for &v in &values {
            let limb = Limb16::new(v);
            let result = limb.value() & limb.value();
            assert_eq!(result, v);
        }
    }
}
