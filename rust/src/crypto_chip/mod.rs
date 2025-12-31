//! Crypto chip integration module for zkir-prover
//!
//! This module converts zkir-crypto witness data into trace rows suitable
//! for multi-chip STARK proving systems (e.g., zkir-prover with Plonky3).
//!
//! ## Architecture
//!
//! The crypto chip design follows the SP1-style multi-chip pattern:
//! - **CPU Chip**: Executes VM instructions, invokes crypto syscalls
//! - **SHA256 Chip**: Dedicated chip for SHA-256 computation (this module)
//! - **Memory Chip**: Handles memory operations
//!
//! All chips are unified in a single STARK proof via cross-chip permutation
//! arguments (LogUp).
//!
//! ## Usage Flow
//!
//! 1. **Witness Generation** (gadgets): Compute SHA-256 witness with all intermediate values
//! 2. **Trace Conversion** (this module): Convert witness → 120-column trace rows
//! 3. **Prover Integration** (zkir-prover): Combine with CPU/Memory chips, prove
//!
//! ## Module Structure
//!
//! - `trace`: Witness → trace row conversion
//! - `interface`: Cross-chip communication types
//! - `columns`: SHA256 chip column layout definitions
//! - `constraints`: Plonky3 AIR constraints for SHA-256 chip
//! - `constraint_helpers`: Helper functions for common constraint patterns

pub mod trace;
pub mod interface;
pub mod columns;
pub mod constraints;
pub mod constraint_helpers;

pub use trace::{Sha256TraceRow, Sha256ChipTrace, witness_to_trace};
pub use interface::{CryptoChipInterface, SyscallEvent};
pub use columns::{Sha256Columns, TOTAL_SHA256_COLUMNS};
pub use constraints::Sha256ChipAir;
