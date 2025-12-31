//! # zkir-crypto
//!
//! Verified cryptographic AIR circuits extracted from Coq.
//!
//! This library contains AIR (Algebraic Intermediate Representation) circuits
//! automatically extracted from formally verified Coq proofs.
//!
//! ## Purpose
//!
//! This crate serves as the extraction target for Coq-verified crypto gadgets,
//! intended for integration with zkir-prover.
//!
//! ## Architecture
//!
//! - `generated/` - Auto-generated Rust code from Coq extraction
//! - `limb_types` - 2-limb representation types for SHA-256 over Mersenne31

#![warn(missing_docs)]
#![deny(unsafe_code)]

/// Auto-generated AIR circuits from Coq verification.
///
/// This module contains code automatically generated from verified Coq proofs.
///
/// NOTE: Temporarily disabled due to Plonky3 API updates.
/// TODO: Regenerate from Coq with updated Plonky3 bindings.
// pub mod generated;

/// 2-Limb representation types for SHA-256 over Mersenne31 field.
///
/// This module provides types for representing 32-bit SHA-256 values
/// as two 16-bit limbs that fit within the Mersenne31 field (2^31 - 1).
pub mod limb_types;

/// Gadget witness generation for 2-limb SHA-256 operations.
///
/// This module provides witness generation functions for all primitive gadgets:
/// - ROTR (rotate right) operations
/// - Bitwise operations (XOR16, AND16, NOT16)
/// - Normalization (carry extraction)
pub mod gadgets;

/// Crypto chip integration for multi-chip STARK provers.
///
/// This module converts zkir-crypto witness data into trace rows suitable
/// for multi-chip proving systems (e.g., zkir-prover with Plonky3).
///
/// Provides:
/// - SHA256 chip trace generation (120 columns × 64 rounds)
/// - Cross-chip communication interfaces
/// - LogUp permutation argument support
pub mod crypto_chip;

#[cfg(test)]
mod tests {
    #[test]
    fn it_works() {
        assert_eq!(2 + 2, 4);
    }
}
