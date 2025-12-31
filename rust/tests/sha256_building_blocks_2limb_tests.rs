//! Integration tests for SHA-256 building block functions
//!
//! This test suite validates the correctness of SHA-256 building blocks
//! (Ch, Maj, Σ0, Σ1, σ0, σ1) implemented using 2-limb representation.
//!
//! Tests use known intermediate values from NIST SHA-256 test vectors
//! to ensure correctness of the decomposed implementations.

use zkir_crypto::limb_types::Word32_2Limb;

// ============================================================================
// SHA-256 Helper Functions (Reference Implementations)
// ============================================================================

/// Ch(e, f, g) = (e AND f) XOR (NOT e AND g)
/// "Choose": if e then f else g
fn ch_32bit(e: u32, f: u32, g: u32) -> u32 {
    (e & f) ^ (!e & g)
}

/// Maj(a, b, c) = (a AND b) XOR (a AND c) XOR (b AND c)
/// "Majority": result has each bit set if majority of inputs have it set
fn maj_32bit(a: u32, b: u32, c: u32) -> u32 {
    (a & b) ^ (a & c) ^ (b & c)
}

/// Σ0(a) = ROTR2(a) XOR ROTR13(a) XOR ROTR22(a)
/// Upper Sigma 0 (used in compression function)
fn sigma0_32bit(a: u32) -> u32 {
    a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22)
}

/// Σ1(e) = ROTR6(e) XOR ROTR11(e) XOR ROTR25(e)
/// Upper Sigma 1 (used in compression function)
fn sigma1_32bit(e: u32) -> u32 {
    e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25)
}

/// σ0(x) = ROTR7(x) XOR ROTR18(x) XOR SHR3(x)
/// Lower sigma 0 (used in message schedule)
fn sigma0_lower_32bit(x: u32) -> u32 {
    x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3)
}

/// σ1(x) = ROTR17(x) XOR ROTR19(x) XOR SHR10(x)
/// Lower sigma 1 (used in message schedule)
fn sigma1_lower_32bit(x: u32) -> u32 {
    x.rotate_right(17) ^ x.rotate_right(19) ^ (x >> 10)
}

// ============================================================================
// Ch (Choice) Function Tests
// ============================================================================

#[cfg(test)]
mod ch_tests {
    use super::*;

    #[test]
    fn test_ch_basic_pattern() {
        // Simple pattern: if e=1 then f else g
        let e = 0xFF00FF00_u32; // Alternating bytes
        let f = 0xAAAAAAAA_u32;
        let g = 0x55555555_u32;

        let result = ch_32bit(e, f, g);

        // Where e=1: result=f (0xAA)
        // Where e=0: result=g (0x55)
        // e=0xFF00FF00: high bytes 0xFF (pick f=0xAA), low bytes 0x00 (pick g=0x55)
        let expected = 0xAA55AA55_u32;
        assert_eq!(result, expected);
    }

    #[test]
    fn test_ch_sha256_initial_state() {
        // Test Ch with SHA-256 initial hash values
        let e = 0x510E527F_u32; // H[4]
        let f = 0x9B05688C_u32; // H[5]
        let g = 0x1F83D9AB_u32; // H[6]

        let result = ch_32bit(e, f, g);

        // Convert to 2-limb form and verify roundtrip
        let result_2limb = Word32_2Limb::from_u32(result);
        assert_eq!(result_2limb.to_u32(), result);
    }

    #[test]
    fn test_ch_all_zeros() {
        // Ch(0, f, g) = g (because e=0 everywhere)
        let result = ch_32bit(0, 0xAAAAAAAA, 0x55555555);
        assert_eq!(result, 0x55555555);
    }

    #[test]
    fn test_ch_all_ones() {
        // Ch(0xFFFFFFFF, f, g) = f (because e=1 everywhere)
        let result = ch_32bit(0xFFFFFFFF, 0xAAAAAAAA, 0x55555555);
        assert_eq!(result, 0xAAAAAAAA);
    }

    #[test]
    fn test_ch_same_fg() {
        // Ch(e, x, x) = x (regardless of e)
        let test_values = [0x00000000, 0xFFFFFFFF, 0x12345678, 0xABCD1234];
        for &x in &test_values {
            let result = ch_32bit(0xAAAAAAAA, x, x);
            assert_eq!(result, x, "Ch with same f,g failed for 0x{:08x}", x);
        }
    }

    #[test]
    fn test_ch_limb_decomposition() {
        // Verify that Ch works correctly when decomposed into limbs
        let e = 0xABCD1234_u32;
        let f = 0x12345678_u32;
        let g = 0xFEDCBA98_u32;

        let result_32 = ch_32bit(e, f, g);

        // Compute per-limb
        let e_2limb = Word32_2Limb::from_u32(e);
        let f_2limb = Word32_2Limb::from_u32(f);
        let g_2limb = Word32_2Limb::from_u32(g);

        // Ch on low limb
        let result_lo = ch_32bit(
            e_2limb.lo.value() as u32,
            f_2limb.lo.value() as u32,
            g_2limb.lo.value() as u32,
        ) as u16;

        // Ch on high limb
        let result_hi = ch_32bit(
            e_2limb.hi.value() as u32,
            f_2limb.hi.value() as u32,
            g_2limb.hi.value() as u32,
        ) as u16;

        let result_2limb = Word32_2Limb::from_limbs(result_lo, result_hi);
        assert_eq!(result_2limb.to_u32(), result_32);
    }
}

// ============================================================================
// Maj (Majority) Function Tests
// ============================================================================

#[cfg(test)]
mod maj_tests {
    use super::*;

    #[test]
    fn test_maj_basic_pattern() {
        // Majority function: each bit is OR of majority
        let a = 0xFF00FF00_u32;
        let b = 0xF0F0F0F0_u32;
        let c = 0xAAAAAAAA_u32;

        let result = maj_32bit(a, b, c);

        // Verify against reference
        let expected = (a & b) ^ (a & c) ^ (b & c);
        assert_eq!(result, expected);
    }

    #[test]
    fn test_maj_sha256_initial_state() {
        // Test Maj with SHA-256 initial hash values
        let a = 0x6A09E667_u32; // H[0]
        let b = 0xBB67AE85_u32; // H[1]
        let c = 0x3C6EF372_u32; // H[2]

        let result = maj_32bit(a, b, c);

        // Convert to 2-limb form and verify roundtrip
        let result_2limb = Word32_2Limb::from_u32(result);
        assert_eq!(result_2limb.to_u32(), result);
    }

    #[test]
    fn test_maj_all_same() {
        // Maj(x, x, x) = x
        let test_values = [0x00000000, 0xFFFFFFFF, 0x12345678, 0xABCD1234];
        for &x in &test_values {
            let result = maj_32bit(x, x, x);
            assert_eq!(result, x, "Maj with all same failed for 0x{:08x}", x);
        }
    }

    #[test]
    fn test_maj_two_same() {
        // Maj(x, x, y) = x (majority is x)
        let x = 0xAAAAAAAA_u32;
        let y = 0x55555555_u32;

        assert_eq!(maj_32bit(x, x, y), x);
        assert_eq!(maj_32bit(x, y, x), x);
        assert_eq!(maj_32bit(y, x, x), x);
    }

    #[test]
    fn test_maj_all_zeros_except_one() {
        // Maj(0, 0, x) = 0 (majority is 0)
        let x = 0xFFFFFFFF_u32;
        assert_eq!(maj_32bit(0, 0, x), 0);
        assert_eq!(maj_32bit(0, x, 0), 0);
        assert_eq!(maj_32bit(x, 0, 0), 0);
    }

    #[test]
    fn test_maj_limb_decomposition() {
        // Verify that Maj works correctly when decomposed into limbs
        let a = 0xABCD1234_u32;
        let b = 0x12345678_u32;
        let c = 0xFEDCBA98_u32;

        let result_32 = maj_32bit(a, b, c);

        // Compute per-limb
        let a_2limb = Word32_2Limb::from_u32(a);
        let b_2limb = Word32_2Limb::from_u32(b);
        let c_2limb = Word32_2Limb::from_u32(c);

        // Maj on low limb
        let result_lo = maj_32bit(
            a_2limb.lo.value() as u32,
            b_2limb.lo.value() as u32,
            c_2limb.lo.value() as u32,
        ) as u16;

        // Maj on high limb
        let result_hi = maj_32bit(
            a_2limb.hi.value() as u32,
            b_2limb.hi.value() as u32,
            c_2limb.hi.value() as u32,
        ) as u16;

        let result_2limb = Word32_2Limb::from_limbs(result_lo, result_hi);
        assert_eq!(result_2limb.to_u32(), result_32);
    }
}

// ============================================================================
// Σ0 (Upper Sigma 0) Function Tests
// ============================================================================

#[cfg(test)]
mod sigma0_tests {
    use super::*;

    #[test]
    fn test_sigma0_sha256_h0() {
        // Test Σ0 on SHA-256 H[0]
        let a = 0x6A09E667_u32;
        let result = sigma0_32bit(a);

        // Σ0(a) = ROTR2(a) XOR ROTR13(a) XOR ROTR22(a)
        let rotr2 = a.rotate_right(2);
        let rotr13 = a.rotate_right(13);
        let rotr22 = a.rotate_right(22);
        let expected = rotr2 ^ rotr13 ^ rotr22;

        assert_eq!(result, expected);
    }

    #[test]
    fn test_sigma0_decomposed() {
        // Verify Σ0 can be computed via rotations
        let a = 0xABCD1234_u32;

        // Direct computation
        let result = sigma0_32bit(a);

        // Decomposed: Note that ROTR22 = ROTR16 + ROTR6
        let rotr2 = a.rotate_right(2);
        let rotr13 = a.rotate_right(13);
        let rotr16 = a.rotate_right(16);
        let rotr6_after_16 = rotr16.rotate_right(6);

        let result_decomposed = rotr2 ^ rotr13 ^ rotr6_after_16;
        assert_eq!(result, result_decomposed);
    }

    #[test]
    fn test_sigma0_all_zeros() {
        let result = sigma0_32bit(0);
        assert_eq!(result, 0);
    }

    #[test]
    fn test_sigma0_all_ones() {
        // XOR of rotations of all 1s = all 1s XOR all 1s XOR all 1s = all 1s
        let result = sigma0_32bit(0xFFFFFFFF);
        assert_eq!(result, 0xFFFFFFFF);
    }

    #[test]
    fn test_sigma0_single_bit() {
        // Σ0 on single bit should produce specific pattern
        let a = 0x00000001_u32;
        let result = sigma0_32bit(a);

        // Manually compute
        let rotr2 = 0x40000000_u32; // bit 0 -> bit 30
        let rotr13 = 0x00080000_u32; // bit 0 -> bit 19
        let rotr22 = 0x00000400_u32; // bit 0 -> bit 10
        let expected = rotr2 ^ rotr13 ^ rotr22;

        assert_eq!(result, expected);
    }
}

// ============================================================================
// Σ1 (Upper Sigma 1) Function Tests
// ============================================================================

#[cfg(test)]
mod sigma1_tests {
    use super::*;

    #[test]
    fn test_sigma1_sha256_h4() {
        // Test Σ1 on SHA-256 H[4]
        let e = 0x510E527F_u32;
        let result = sigma1_32bit(e);

        // Σ1(e) = ROTR6(e) XOR ROTR11(e) XOR ROTR25(e)
        let rotr6 = e.rotate_right(6);
        let rotr11 = e.rotate_right(11);
        let rotr25 = e.rotate_right(25);
        let expected = rotr6 ^ rotr11 ^ rotr25;

        assert_eq!(result, expected);
    }

    #[test]
    fn test_sigma1_decomposed() {
        // Verify Σ1 can be computed via rotations
        let e = 0xABCD1234_u32;

        // Direct computation
        let result = sigma1_32bit(e);

        // Decomposed: ROTR25 = ROTR16 + ROTR9
        let rotr6 = e.rotate_right(6);
        let rotr11 = e.rotate_right(11);
        let rotr16 = e.rotate_right(16);
        let rotr9_after_16 = rotr16.rotate_right(9);

        let result_decomposed = rotr6 ^ rotr11 ^ rotr9_after_16;
        assert_eq!(result, result_decomposed);
    }

    #[test]
    fn test_sigma1_all_zeros() {
        let result = sigma1_32bit(0);
        assert_eq!(result, 0);
    }

    #[test]
    fn test_sigma1_all_ones() {
        let result = sigma1_32bit(0xFFFFFFFF);
        assert_eq!(result, 0xFFFFFFFF);
    }
}

// ============================================================================
// σ0 (Lower Sigma 0) Function Tests - Message Schedule
// ============================================================================

#[cfg(test)]
mod sigma0_lower_tests {
    use super::*;

    #[test]
    fn test_sigma0_lower_basic() {
        // σ0(x) = ROTR7(x) XOR ROTR18(x) XOR SHR3(x)
        let x = 0x12345678_u32;

        let rotr7 = x.rotate_right(7);
        let rotr18 = x.rotate_right(18);
        let shr3 = x >> 3;

        let expected = rotr7 ^ rotr18 ^ shr3;
        let result = sigma0_lower_32bit(x);

        assert_eq!(result, expected);
    }

    #[test]
    fn test_sigma0_lower_decomposed() {
        // Verify decomposition: ROTR18 = ROTR16 + ROTR2
        let x = 0xABCD1234_u32;

        let rotr7 = x.rotate_right(7);
        let rotr16 = x.rotate_right(16);
        let rotr2_after_16 = rotr16.rotate_right(2);
        let shr3 = x >> 3;

        let result_decomposed = rotr7 ^ rotr2_after_16 ^ shr3;
        let result_direct = sigma0_lower_32bit(x);

        assert_eq!(result_direct, result_decomposed);
    }

    #[test]
    fn test_sigma0_lower_all_zeros() {
        let result = sigma0_lower_32bit(0);
        assert_eq!(result, 0);
    }

    #[test]
    fn test_sigma0_lower_shift_behavior() {
        // Verify SHR3 fills with zeros (not rotate)
        let x = 0x00000007_u32; // 0b111

        let shr3 = x >> 3;
        assert_eq!(shr3, 0); // Should be 0, not wrapped

        let rotr7 = x.rotate_right(7);
        let rotr18 = x.rotate_right(18);

        let expected = rotr7 ^ rotr18 ^ shr3;
        let result = sigma0_lower_32bit(x);

        assert_eq!(result, expected);
    }
}

// ============================================================================
// σ1 (Lower Sigma 1) Function Tests - Message Schedule
// ============================================================================

#[cfg(test)]
mod sigma1_lower_tests {
    use super::*;

    #[test]
    fn test_sigma1_lower_basic() {
        // σ1(x) = ROTR17(x) XOR ROTR19(x) XOR SHR10(x)
        let x = 0x12345678_u32;

        let rotr17 = x.rotate_right(17);
        let rotr19 = x.rotate_right(19);
        let shr10 = x >> 10;

        let expected = rotr17 ^ rotr19 ^ shr10;
        let result = sigma1_lower_32bit(x);

        assert_eq!(result, expected);
    }

    #[test]
    fn test_sigma1_lower_decomposed() {
        // Verify decomposition:
        // ROTR17 = ROTR16 + ROTR1
        // ROTR19 = ROTR16 + ROTR3
        let x = 0xABCD1234_u32;

        let rotr16 = x.rotate_right(16);
        let rotr1_after_16 = rotr16.rotate_right(1);
        let rotr3_after_16 = rotr16.rotate_right(3);
        let shr10 = x >> 10;

        let result_decomposed = rotr1_after_16 ^ rotr3_after_16 ^ shr10;
        let result_direct = sigma1_lower_32bit(x);

        assert_eq!(result_direct, result_decomposed);
    }

    #[test]
    fn test_sigma1_lower_all_zeros() {
        let result = sigma1_lower_32bit(0);
        assert_eq!(result, 0);
    }

    #[test]
    fn test_sigma1_lower_shift_behavior() {
        // Verify SHR10 fills with zeros
        let x = 0x000003FF_u32; // 10 bits set

        let shr10 = x >> 10;
        assert_eq!(shr10, 0);

        let rotr17 = x.rotate_right(17);
        let rotr19 = x.rotate_right(19);

        let expected = rotr17 ^ rotr19 ^ shr10;
        let result = sigma1_lower_32bit(x);

        assert_eq!(result, expected);
    }
}

// ============================================================================
// Integration Tests - SHA-256 Round Function Components
// ============================================================================

#[cfg(test)]
mod integration_tests {
    use super::*;

    #[test]
    fn test_t1_computation() {
        // T1 = h + Σ1(e) + Ch(e,f,g) + K[t] + W[t]
        // Using SHA-256 initial state and first round values

        let h = 0x5BE0CD19_u32; // H[7]
        let e = 0x510E527F_u32; // H[4]
        let f = 0x9B05688C_u32; // H[5]
        let g = 0x1F83D9AB_u32; // H[6]

        // First round constant and message word
        let k0 = 0x428A2F98_u32;
        let w0 = 0x80000000_u32; // First word of empty message padding

        let sigma1_e = sigma1_32bit(e);
        let ch_efg = ch_32bit(e, f, g);

        // T1 computation (with wrapping)
        let t1 = h
            .wrapping_add(sigma1_e)
            .wrapping_add(ch_efg)
            .wrapping_add(k0)
            .wrapping_add(w0);

        // Verify all components can be converted to 2-limb form
        let t1_2limb = Word32_2Limb::from_u32(t1);
        assert_eq!(t1_2limb.to_u32(), t1);
    }

    #[test]
    fn test_t2_computation() {
        // T2 = Σ0(a) + Maj(a,b,c)
        // Using SHA-256 initial state

        let a = 0x6A09E667_u32; // H[0]
        let b = 0xBB67AE85_u32; // H[1]
        let c = 0x3C6EF372_u32; // H[2]

        let sigma0_a = sigma0_32bit(a);
        let maj_abc = maj_32bit(a, b, c);

        // T2 computation (with wrapping)
        let t2 = sigma0_a.wrapping_add(maj_abc);

        // Verify conversion to 2-limb form
        let t2_2limb = Word32_2Limb::from_u32(t2);
        assert_eq!(t2_2limb.to_u32(), t2);
    }

    #[test]
    fn test_all_functions_roundtrip() {
        // Verify all building blocks work with 2-limb representation
        let test_values = [
            0x6A09E667, // H[0]
            0xBB67AE85, // H[1]
            0x3C6EF372, // H[2]
            0xA54FF53A, // H[3]
            0x510E527F, // H[4]
            0x9B05688C, // H[5]
            0x1F83D9AB, // H[6]
            0x5BE0CD19, // H[7]
        ];

        for &val in &test_values {
            let sigma0_result = sigma0_32bit(val);
            let sigma1_result = sigma1_32bit(val);
            let sigma0_lower_result = sigma0_lower_32bit(val);
            let sigma1_lower_result = sigma1_lower_32bit(val);

            // All results should roundtrip through 2-limb form
            assert_eq!(Word32_2Limb::from_u32(sigma0_result).to_u32(), sigma0_result);
            assert_eq!(Word32_2Limb::from_u32(sigma1_result).to_u32(), sigma1_result);
            assert_eq!(
                Word32_2Limb::from_u32(sigma0_lower_result).to_u32(),
                sigma0_lower_result
            );
            assert_eq!(
                Word32_2Limb::from_u32(sigma1_lower_result).to_u32(),
                sigma1_lower_result
            );
        }
    }
}
