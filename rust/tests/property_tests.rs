//! Property-Based Tests for Generated Gadgets
//!
//! These tests use proptest to verify gadget properties hold for arbitrary inputs.

use p3_field::PrimeField32;
use proptest::prelude::*;
use zkir_crypto::generated::gadgets::*;

/// Maximum value that fits in Mersenne31 field without reduction
const MAX_FIELD_VALUE: u64 = (1u64 << 31) - 2;

/// Maximum 32-bit value
const MAX_U32: u64 = 0xFFFFFFFF;

/// Strategy for generating valid 32-bit inputs
fn u32_input() -> impl Strategy<Value = u64> {
    0u64..=MAX_U32
}

/// Strategy for generating inputs that fit in the field without reduction
fn field_safe_input() -> impl Strategy<Value = u64> {
    0u64..=MAX_FIELD_VALUE
}

// ============================================================================
// XOR Gadget Properties
// ============================================================================

mod xor_properties {
    use super::*;

    proptest! {
        /// XOR is commutative: a XOR b = b XOR a
        #[test]
        fn xor_commutative(a in u32_input(), b in u32_input()) {
            let trace1 = XorGadget::generate_trace(&[a, b]);
            let trace2 = XorGadget::generate_trace(&[b, a]);

            // Output should be the same regardless of input order
            prop_assert_eq!(trace1[2], trace2[2]);
        }

        /// XOR with self is zero: a XOR a = 0
        #[test]
        fn xor_self_is_zero(a in u32_input()) {
            let trace = XorGadget::generate_trace(&[a, a]);
            prop_assert_eq!(trace[2].as_canonical_u32(), 0);
        }

        /// XOR with zero is identity: a XOR 0 = a
        #[test]
        fn xor_zero_identity(a in field_safe_input()) {
            let trace = XorGadget::generate_trace(&[a, 0]);
            prop_assert_eq!(trace[2].as_canonical_u32(), a as u32);
        }

        /// XOR byte decomposition is consistent
        #[test]
        fn xor_byte_decomposition(a in u32_input(), b in u32_input()) {
            let trace = XorGadget::generate_trace(&[a, b]);

            // Bytes of a (wires 3-6)
            for i in 0..4 {
                let expected = ((a >> (i * 8)) & 0xFF) as u32;
                prop_assert_eq!(trace[3 + i].as_canonical_u32(), expected);
            }

            // Bytes of b (wires 7-10)
            for i in 0..4 {
                let expected = ((b >> (i * 8)) & 0xFF) as u32;
                prop_assert_eq!(trace[7 + i].as_canonical_u32(), expected);
            }

            // XOR bytes should equal byte-wise XOR
            let xor_result = a ^ b;
            for i in 0..4 {
                let expected = ((xor_result >> (i * 8)) & 0xFF) as u32;
                prop_assert_eq!(trace[11 + i].as_canonical_u32(), expected);
            }
        }

        /// XOR result matches spec (with field reduction)
        #[test]
        fn xor_matches_spec(a in u32_input(), b in u32_input()) {
            let trace = XorGadget::generate_trace(&[a, b]);
            let xor_result = a ^ b;
            // XOR result is stored in field, so apply modular reduction
            let modulus = (1u64 << 31) - 1;
            let expected = (xor_result % modulus) as u32;
            prop_assert_eq!(trace[2].as_canonical_u32(), expected);
        }
    }
}

// ============================================================================
// AND Gadget Properties
// ============================================================================

mod and_properties {
    use super::*;

    proptest! {
        /// AND is commutative: a AND b = b AND a
        #[test]
        fn and_commutative(a in u32_input(), b in u32_input()) {
            let trace1 = AndGadget::generate_trace(&[a, b]);
            let trace2 = AndGadget::generate_trace(&[b, a]);
            prop_assert_eq!(trace1[2], trace2[2]);
        }

        /// AND with zero is zero: a AND 0 = 0
        #[test]
        fn and_zero_is_zero(a in u32_input()) {
            let trace = AndGadget::generate_trace(&[a, 0]);
            prop_assert_eq!(trace[2].as_canonical_u32(), 0);
        }

        /// AND with all ones is identity (for 32-bit): a AND 0xFFFFFFFF = a
        #[test]
        fn and_ones_identity(a in field_safe_input()) {
            let trace = AndGadget::generate_trace(&[a, MAX_U32]);
            prop_assert_eq!(trace[2].as_canonical_u32(), a as u32);
        }

        /// AND is idempotent: a AND a = a
        #[test]
        fn and_idempotent(a in field_safe_input()) {
            let trace = AndGadget::generate_trace(&[a, a]);
            prop_assert_eq!(trace[2].as_canonical_u32(), a as u32);
        }

        /// AND result matches spec (with field reduction)
        #[test]
        fn and_matches_spec(a in u32_input(), b in u32_input()) {
            let trace = AndGadget::generate_trace(&[a, b]);
            let and_result = a & b;
            // AND result is stored in field, so apply modular reduction
            let modulus = (1u64 << 31) - 1;
            let expected = (and_result % modulus) as u32;
            prop_assert_eq!(trace[2].as_canonical_u32(), expected);
        }
    }
}

// ============================================================================
// OR Gadget Properties
// ============================================================================

mod or_properties {
    use super::*;

    const MODULUS: u64 = (1u64 << 31) - 1;

    proptest! {
        /// OR is commutative: a OR b = b OR a
        #[test]
        fn or_commutative(a in u32_input(), b in u32_input()) {
            let trace1 = OrGadget::generate_trace(&[a, b]);
            let trace2 = OrGadget::generate_trace(&[b, a]);
            prop_assert_eq!(trace1[2], trace2[2]);
        }

        /// OR with zero is identity: a OR 0 = a (for field-safe values)
        #[test]
        fn or_zero_identity(a in field_safe_input()) {
            let trace = OrGadget::generate_trace(&[a, 0]);
            prop_assert_eq!(trace[2].as_canonical_u32(), a as u32);
        }

        /// OR is idempotent: a OR a = a (for field-safe values)
        #[test]
        fn or_idempotent(a in field_safe_input()) {
            let trace = OrGadget::generate_trace(&[a, a]);
            prop_assert_eq!(trace[2].as_canonical_u32(), a as u32);
        }

        /// OR result matches spec (with field reduction)
        #[test]
        fn or_matches_spec(a in u32_input(), b in u32_input()) {
            let trace = OrGadget::generate_trace(&[a, b]);
            let or_result = a | b;
            let expected = (or_result % MODULUS) as u32;
            prop_assert_eq!(trace[2].as_canonical_u32(), expected);
        }
    }
}

// ============================================================================
// NOT Gadget Properties
// ============================================================================

mod not_properties {
    use super::*;

    const MODULUS: u64 = (1u64 << 31) - 1;

    proptest! {
        /// NOT of zero is all ones (field-reduced)
        #[test]
        fn not_zero_is_ones(_dummy in 0u32..1u32) {
            let trace = NotGadget::generate_trace(&[0]);
            let expected = (MAX_U32 % MODULUS) as u32;
            prop_assert_eq!(trace[1].as_canonical_u32(), expected);
        }

        /// NOT of all ones is zero
        #[test]
        fn not_ones_is_zero(_dummy in 0u32..1u32) {
            let trace = NotGadget::generate_trace(&[MAX_U32]);
            prop_assert_eq!(trace[1].as_canonical_u32(), 0);
        }

        /// NOT result matches spec (with field reduction)
        #[test]
        fn not_matches_spec(a in u32_input()) {
            let trace = NotGadget::generate_trace(&[a]);
            let not_result = !a & MAX_U32;
            let expected = (not_result % MODULUS) as u32;
            prop_assert_eq!(trace[1].as_canonical_u32(), expected);
        }

        /// NOT byte decomposition is consistent
        #[test]
        fn not_byte_decomposition(a in u32_input()) {
            let trace = NotGadget::generate_trace(&[a]);
            let not_result = !a & MAX_U32;

            // Input bytes (wires 2-5)
            for i in 0..4 {
                let expected = ((a >> (i * 8)) & 0xFF) as u32;
                prop_assert_eq!(trace[2 + i].as_canonical_u32(), expected);
            }

            // NOT result bytes (wires 6-9)
            for i in 0..4 {
                let expected = ((not_result >> (i * 8)) & 0xFF) as u32;
                prop_assert_eq!(trace[6 + i].as_canonical_u32(), expected);
            }
        }
    }
}

// ============================================================================
// ADD32 Gadget Properties
// ============================================================================

mod add32_properties {
    use super::*;

    const MODULUS: u64 = (1u64 << 31) - 1;

    proptest! {
        /// ADD32 is commutative: a + b = b + a
        #[test]
        fn add32_commutative(a in u32_input(), b in u32_input()) {
            let trace1 = Add32Gadget::generate_trace(&[a, b]);
            let trace2 = Add32Gadget::generate_trace(&[b, a]);
            prop_assert_eq!(trace1[2], trace2[2]);
        }

        /// ADD32 with zero is identity: a + 0 = a
        #[test]
        fn add32_zero_identity(a in field_safe_input()) {
            let trace = Add32Gadget::generate_trace(&[a, 0]);
            prop_assert_eq!(trace[2].as_canonical_u32(), a as u32);
        }

        /// ADD32 result matches spec (mod 2^32, with field reduction)
        #[test]
        fn add32_matches_spec(a in u32_input(), b in u32_input()) {
            let trace = Add32Gadget::generate_trace(&[a, b]);
            let add_result = (a as u32).wrapping_add(b as u32) as u64;
            // Result is stored in field, so apply modular reduction
            let expected = (add_result % MODULUS) as u32;
            prop_assert_eq!(trace[2].as_canonical_u32(), expected);
        }

        /// ADD32 overflow wraps correctly (with field reduction)
        #[test]
        fn add32_overflow_wraps(a in (MAX_U32 / 2)..=MAX_U32, b in (MAX_U32 / 2)..=MAX_U32) {
            let trace = Add32Gadget::generate_trace(&[a, b]);
            let add_result = (a as u32).wrapping_add(b as u32) as u64;
            // Result is stored in field, so apply modular reduction
            let expected = (add_result % MODULUS) as u32;
            prop_assert_eq!(trace[2].as_canonical_u32(), expected);
        }
    }
}

// ============================================================================
// ROTR Gadget Properties
// ============================================================================

mod rotr_properties {
    use super::*;

    const MODULUS: u64 = (1u64 << 31) - 1;

    proptest! {
        /// ROTR2 matches spec
        #[test]
        fn rotr2_matches_spec(a in u32_input()) {
            let trace = rotr2::Rotr2Gadget::generate_trace(&[a]);
            let rotated = (a as u32).rotate_right(2) as u64;
            let expected = (rotated % MODULUS) as u32;
            prop_assert_eq!(trace[1].as_canonical_u32(), expected);
        }

        /// ROTR7 matches spec
        #[test]
        fn rotr7_matches_spec(a in u32_input()) {
            let trace = rotr7::Rotr7Gadget::generate_trace(&[a]);
            let rotated = (a as u32).rotate_right(7) as u64;
            let expected = (rotated % MODULUS) as u32;
            prop_assert_eq!(trace[1].as_canonical_u32(), expected);
        }

        /// ROTR17 matches spec
        #[test]
        fn rotr17_matches_spec(a in u32_input()) {
            let trace = rotr17::Rotr17Gadget::generate_trace(&[a]);
            let rotated = (a as u32).rotate_right(17) as u64;
            let expected = (rotated % MODULUS) as u32;
            prop_assert_eq!(trace[1].as_canonical_u32(), expected);
        }

        /// ROTR byte decomposition is consistent
        #[test]
        fn rotr7_byte_decomposition(a in u32_input()) {
            let trace = rotr7::Rotr7Gadget::generate_trace(&[a]);
            let rotated = (a as u32).rotate_right(7) as u64;

            // Input bytes (wires 2-5)
            for i in 0..4 {
                let expected = ((a >> (i * 8)) & 0xFF) as u32;
                prop_assert_eq!(trace[2 + i].as_canonical_u32(), expected);
            }

            // Result bytes (wires 6-9)
            for i in 0..4 {
                let expected = ((rotated >> (i * 8)) & 0xFF) as u32;
                prop_assert_eq!(trace[6 + i].as_canonical_u32(), expected);
            }
        }
    }
}

// ============================================================================
// SHR Gadget Properties
// ============================================================================

mod shr_properties {
    use super::*;

    proptest! {
        /// SHR3 matches spec
        #[test]
        fn shr3_matches_spec(a in u32_input()) {
            let trace = shr3::Shr3Gadget::generate_trace(&[a]);
            let expected = (a >> 3) as u32;
            prop_assert_eq!(trace[1].as_canonical_u32(), expected);
        }

        /// SHR10 matches spec
        #[test]
        fn shr10_matches_spec(a in u32_input()) {
            let trace = shr10::Shr10Gadget::generate_trace(&[a]);
            let expected = (a >> 10) as u32;
            prop_assert_eq!(trace[1].as_canonical_u32(), expected);
        }

        /// SHR zeros high bits
        #[test]
        fn shr3_zeros_high_bits(a in u32_input()) {
            let trace = shr3::Shr3Gadget::generate_trace(&[a]);
            let result = trace[1].as_canonical_u32();
            // Top 3 bits should be 0
            prop_assert_eq!(result >> 29, 0);
        }

        /// SHR10 zeros high bits
        #[test]
        fn shr10_zeros_high_bits(a in u32_input()) {
            let trace = shr10::Shr10Gadget::generate_trace(&[a]);
            let result = trace[1].as_canonical_u32();
            // Top 10 bits should be 0
            prop_assert_eq!(result >> 22, 0);
        }
    }
}

// ============================================================================
// XOR3 Gadget Properties
// ============================================================================

mod xor3_properties {
    use super::*;

    const MODULUS: u64 = (1u64 << 31) - 1;

    proptest! {
        /// XOR3 is associative (order doesn't matter)
        #[test]
        fn xor3_associative(a in u32_input(), b in u32_input(), c in u32_input()) {
            let trace = Xor3Gadget::generate_trace(&[a, b, c]);
            let expected = ((a ^ b ^ c) % MODULUS) as u32;
            prop_assert_eq!(trace[3].as_canonical_u32(), expected);
        }

        /// XOR3 with two identical values equals third
        #[test]
        fn xor3_cancel_pair(a in field_safe_input(), b in u32_input()) {
            let trace = Xor3Gadget::generate_trace(&[a, b, b]);
            // a XOR b XOR b = a (but may be field-reduced)
            let expected = (a % MODULUS) as u32;
            prop_assert_eq!(trace[3].as_canonical_u32(), expected);
        }

        /// XOR3 with all zeros is zero
        #[test]
        fn xor3_zeros(_dummy in 0u32..1u32) {
            let trace = Xor3Gadget::generate_trace(&[0, 0, 0]);
            prop_assert_eq!(trace[3].as_canonical_u32(), 0);
        }
    }
}

// ============================================================================
// Trace Width Properties
// ============================================================================

mod trace_properties {
    use super::*;

    proptest! {
        /// XOR trace has correct width
        #[test]
        fn xor_trace_width(a in u32_input(), b in u32_input()) {
            let trace = XorGadget::generate_trace(&[a, b]);
            prop_assert_eq!(trace.len(), XorGadget::TRACE_WIDTH);
        }

        /// AND trace has correct width
        #[test]
        fn and_trace_width(a in u32_input(), b in u32_input()) {
            let trace = AndGadget::generate_trace(&[a, b]);
            prop_assert_eq!(trace.len(), AndGadget::TRACE_WIDTH);
        }

        /// OR trace has correct width
        #[test]
        fn or_trace_width(a in u32_input(), b in u32_input()) {
            let trace = OrGadget::generate_trace(&[a, b]);
            prop_assert_eq!(trace.len(), OrGadget::TRACE_WIDTH);
        }

        /// NOT trace has correct width
        #[test]
        fn not_trace_width(a in u32_input()) {
            let trace = NotGadget::generate_trace(&[a]);
            prop_assert_eq!(trace.len(), NotGadget::TRACE_WIDTH);
        }

        /// ADD32 trace has correct width
        #[test]
        fn add32_trace_width(a in u32_input(), b in u32_input()) {
            let trace = Add32Gadget::generate_trace(&[a, b]);
            prop_assert_eq!(trace.len(), Add32Gadget::TRACE_WIDTH);
        }
    }
}
