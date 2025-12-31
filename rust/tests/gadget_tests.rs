//! Tests for generated gadgets
//!
//! These tests verify that the generated gadgets compute correct values
//! and that their trace generation matches the expected semantics.

use p3_field::PrimeField32;
use p3_mersenne_31::Mersenne31;
use zkir_crypto::generated::gadgets::*;

/// Helper to extract u32 from Mersenne31 field element
fn to_u32(f: Mersenne31) -> u32 {
    f.as_canonical_u32()
}

/// Helper to extract u64 from two Mersenne31 values (if needed)
fn trace_to_u32(trace: &[Mersenne31], idx: usize) -> u32 {
    to_u32(trace[idx])
}

mod xor_tests {
    use super::*;

    #[test]
    fn test_xor_basic() {
        let inputs = [0x12345678u64, 0x9ABCDEF0u64];
        let trace = XorGadget::generate_trace(&inputs);

        assert_eq!(trace.len(), XorGadget::TRACE_WIDTH);

        // Input wires
        assert_eq!(trace_to_u32(&trace, 0), 0x12345678);
        assert_eq!(trace_to_u32(&trace, 1) as u64, 0x9ABCDEF0u64 % ((1u64 << 31) - 1));

        // Output wire (XOR result)
        let expected = 0x12345678u64 ^ 0x9ABCDEF0u64;
        assert_eq!(trace_to_u32(&trace, 2) as u64, expected % ((1u64 << 31) - 1));
    }

    #[test]
    fn test_xor_zeros() {
        let inputs = [0u64, 0u64];
        let trace = XorGadget::generate_trace(&inputs);

        assert_eq!(trace_to_u32(&trace, 0), 0);
        assert_eq!(trace_to_u32(&trace, 1), 0);
        assert_eq!(trace_to_u32(&trace, 2), 0); // 0 XOR 0 = 0
    }

    #[test]
    fn test_xor_self() {
        let inputs = [0xFFFFFFFFu64, 0xFFFFFFFFu64];
        let trace = XorGadget::generate_trace(&inputs);

        // x XOR x = 0
        assert_eq!(trace_to_u32(&trace, 2), 0);
    }

    #[test]
    fn test_xor_identity() {
        let inputs = [0x12345678u64, 0u64];
        let trace = XorGadget::generate_trace(&inputs);

        // x XOR 0 = x
        assert_eq!(trace_to_u32(&trace, 2), 0x12345678);
    }
}

mod and_tests {
    use super::*;

    #[test]
    fn test_and_basic() {
        let inputs = [0xFF00FF00u64, 0x0F0F0F0Fu64];
        let trace = AndGadget::generate_trace(&inputs);

        assert_eq!(trace.len(), AndGadget::TRACE_WIDTH);

        // Output wire (AND result)
        let expected = 0xFF00FF00u64 & 0x0F0F0F0Fu64;
        assert_eq!(trace_to_u32(&trace, 2), expected as u32);
    }

    #[test]
    fn test_and_zeros() {
        let inputs = [0xFFFFFFFFu64, 0u64];
        let trace = AndGadget::generate_trace(&inputs);

        // x AND 0 = 0
        assert_eq!(trace_to_u32(&trace, 2), 0);
    }

    #[test]
    fn test_and_ones() {
        let inputs = [0x12345678u64, 0xFFFFFFFFu64];
        let trace = AndGadget::generate_trace(&inputs);

        // x AND 0xFFFFFFFF = x (for 32-bit values)
        assert_eq!(trace_to_u32(&trace, 2), 0x12345678);
    }
}

mod or_tests {
    use super::*;

    const MODULUS: u64 = (1u64 << 31) - 1;

    #[test]
    fn test_or_basic() {
        let inputs = [0xFF00FF00u64, 0x00FF00FFu64];
        let trace = OrGadget::generate_trace(&inputs);

        assert_eq!(trace.len(), OrGadget::TRACE_WIDTH);

        // Output wire (OR result) - reduced mod field since 0xFFFFFFFF > 2^31-1
        let or_result = (0xFF00FF00u64 | 0x00FF00FFu64) & 0xFFFFFFFF;
        let expected = (or_result % MODULUS) as u32;
        assert_eq!(trace_to_u32(&trace, 2), expected);
    }

    #[test]
    fn test_or_zeros() {
        let inputs = [0u64, 0u64];
        let trace = OrGadget::generate_trace(&inputs);

        assert_eq!(trace_to_u32(&trace, 2), 0);
    }

    #[test]
    fn test_or_identity() {
        let inputs = [0x12345678u64, 0u64];
        let trace = OrGadget::generate_trace(&inputs);

        // x OR 0 = x
        assert_eq!(trace_to_u32(&trace, 2), 0x12345678);
    }
}

mod not_tests {
    use super::*;

    const MODULUS: u64 = (1u64 << 31) - 1;

    #[test]
    fn test_not_basic() {
        let inputs = [0x12345678u64];
        let trace = NotGadget::generate_trace(&inputs);

        assert_eq!(trace.len(), NotGadget::TRACE_WIDTH);

        // Output wire (NOT result, masked to 32 bits, reduced mod field)
        let not_result = !0x12345678u64 & 0xFFFFFFFF;
        let expected = (not_result % MODULUS) as u32;
        assert_eq!(trace_to_u32(&trace, 1), expected);
    }

    #[test]
    fn test_not_zeros() {
        let inputs = [0u64];
        let trace = NotGadget::generate_trace(&inputs);

        // NOT 0 = 0xFFFFFFFF, reduced mod field
        let not_result = !0u64 & 0xFFFFFFFF;
        let expected = (not_result % MODULUS) as u32;
        assert_eq!(trace_to_u32(&trace, 1), expected);
    }

    #[test]
    fn test_not_ones() {
        let inputs = [0xFFFFFFFFu64];
        let trace = NotGadget::generate_trace(&inputs);

        // NOT 0xFFFFFFFF = 0
        assert_eq!(trace_to_u32(&trace, 1), 0);
    }
}

mod add32_tests {
    use super::*;

    #[test]
    fn test_add32_basic() {
        let inputs = [100u64, 200u64];
        let trace = Add32Gadget::generate_trace(&inputs);

        assert_eq!(trace.len(), Add32Gadget::TRACE_WIDTH);

        // Output should be 300
        assert_eq!(trace_to_u32(&trace, 2), 300);
    }

    #[test]
    fn test_add32_overflow() {
        let inputs = [0xFFFFFFFFu64, 1u64];
        let trace = Add32Gadget::generate_trace(&inputs);

        // 0xFFFFFFFF + 1 should wrap to 0 (mod 2^32)
        assert_eq!(trace_to_u32(&trace, 2), 0);
    }

    #[test]
    fn test_add32_large() {
        let inputs = [0x80000000u64, 0x80000000u64];
        let trace = Add32Gadget::generate_trace(&inputs);

        // 0x80000000 + 0x80000000 = 0x100000000 mod 2^32 = 0
        assert_eq!(trace_to_u32(&trace, 2), 0);
    }
}

mod rotr_tests {
    use super::*;

    const MODULUS: u64 = (1u64 << 31) - 1;

    // Helper: compute 32-bit rotation then reduce mod field
    fn rotr32_mod_field(x: u64, r: u32) -> u32 {
        let rotated = (x as u32).rotate_right(r) as u64;
        (rotated % MODULUS) as u32
    }

    #[test]
    fn test_rotr2() {
        let inputs = [0x12345678u64];
        let trace = rotr2::Rotr2Gadget::generate_trace(&inputs);

        // ROTR(0x12345678, 2) = 0x048D159E (fits in field)
        let expected = rotr32_mod_field(0x12345678, 2);
        assert_eq!(trace_to_u32(&trace, 1), expected);
    }

    #[test]
    fn test_rotr7() {
        let inputs = [0x12345678u64];
        let trace = rotr7::Rotr7Gadget::generate_trace(&inputs);

        // ROTR(0x12345678, 7) = 0xF02468AC which exceeds field, reduced mod 2^31-1
        let expected = rotr32_mod_field(0x12345678, 7);
        assert_eq!(trace_to_u32(&trace, 1), expected);
    }

    #[test]
    fn test_rotr17() {
        let inputs = [0x12345678u64];
        let trace = rotr17::Rotr17Gadget::generate_trace(&inputs);

        // ROTR(0x12345678, 17) = 0x2B3C091A which exceeds field, reduced mod 2^31-1
        let expected = rotr32_mod_field(0x12345678, 17);
        assert_eq!(trace_to_u32(&trace, 1), expected);
    }
}

mod shr_tests {
    use super::*;

    #[test]
    fn test_shr3() {
        let inputs = [0x12345678u64];
        let trace = shr3::Shr3Gadget::generate_trace(&inputs);

        let expected = 0x12345678u32 >> 3;
        assert_eq!(trace_to_u32(&trace, 1), expected);
    }

    #[test]
    fn test_shr10() {
        let inputs = [0x12345678u64];
        let trace = shr10::Shr10Gadget::generate_trace(&inputs);

        let expected = 0x12345678u32 >> 10;
        assert_eq!(trace_to_u32(&trace, 1), expected);
    }
}

mod xor3_tests {
    use super::*;

    #[test]
    fn test_xor3_basic() {
        let inputs = [0x12345678u64, 0x9ABCDEF0u64, 0x55AA55AAu64];
        let trace = Xor3Gadget::generate_trace(&inputs);

        assert_eq!(trace.len(), Xor3Gadget::TRACE_WIDTH);

        // Output is XOR of all three inputs (mod field)
        let expected = (0x12345678u64 ^ 0x9ABCDEF0u64 ^ 0x55AA55AAu64) % ((1u64 << 31) - 1);
        assert_eq!(trace_to_u32(&trace, 3) as u64, expected);
    }
}

