//! Plonky3 AIR constraints for SHA-256 crypto chip
//!
//! This module implements the algebraic constraints for the SHA-256 crypto chip
//! in Plonky3 AIR format. All constraints are expressed as polynomial equations
//! that must evaluate to zero on a valid execution trace.
//!
//! ## Constraint Categories
//!
//! 1. **ROTR (Rotate Right)**: Decomposition and recombination constraints
//! 2. **Bitwise**: XOR/AND/NOT with byte-level lookups
//! 3. **Normalization**: Carry extraction and range checks
//! 4. **Round State**: SHA-256 round function constraints
//! 5. **Cross-Chip**: Permutation arguments for CPU ↔ SHA256 linking

use core::borrow::Borrow;

use p3_air::{Air, AirBuilder, BaseAir};
use p3_field::Field;
use p3_matrix::Matrix;

use super::columns::{Sha256Columns, TOTAL_SHA256_COLUMNS};

/// SHA-256 Crypto Chip AIR
///
/// Implements all constraints for the SHA-256 compression function
/// using the 2-limb decomposition over Mersenne31 field.
#[derive(Clone, Debug)]
pub struct Sha256ChipAir {
    /// Number of trace columns (always 120 for SHA-256 chip)
    pub num_columns: usize,
}

impl Sha256ChipAir {
    /// Create a new SHA-256 chip AIR
    pub fn new() -> Self {
        Self {
            num_columns: TOTAL_SHA256_COLUMNS,
        }
    }
}

impl Default for Sha256ChipAir {
    fn default() -> Self {
        Self::new()
    }
}

impl<F: Field> BaseAir<F> for Sha256ChipAir {
    fn width(&self) -> usize {
        self.num_columns
    }
}

impl<AB: AirBuilder> Air<AB> for Sha256ChipAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let local: &[AB::Var] = (*local).borrow();
        let next = main.row_slice(1);
        let next: &[AB::Var] = (*next).borrow();

        // ==================== Round State Transition Constraints ====================
        self.eval_round_transition(builder, local, next);

        // ==================== ROTR Constraints ====================
        // Σ1(e): ROTR6(e) ⊕ ROTR11(e) ⊕ ROTR25(e)
        self.eval_sigma1_constraints(builder, local);

        // Σ0(a): ROTR2(a) ⊕ ROTR13(a) ⊕ ROTR22(a)
        self.eval_sigma0_constraints(builder, local);

        // ==================== Bitwise Constraints ====================
        // Ch(e,f,g) = (e AND f) XOR (NOT e AND g)
        self.eval_ch_constraints(builder, local);

        // Maj(a,b,c) = (a AND b) XOR (a AND c) XOR (b AND c)
        self.eval_maj_constraints(builder, local);

        // ==================== Normalization Constraints ====================
        // T1 = h + Σ1(e) + Ch(e,f,g) + K[t] + W[t]
        self.eval_t1_constraints(builder, local);

        // T2 = Σ0(a) + Maj(a,b,c)
        self.eval_t2_constraints(builder, local);

        // ==================== Cross-Chip Constraints ====================
        // Link to CPU chip via syscall_id (evaluated separately via LogUp)
    }
}

impl Sha256ChipAir {
    /// Evaluate round state transition constraints
    ///
    /// Ensures that the state properly rotates from round t to round t+1:
    /// - a' = T1 + T2
    /// - b' = a
    /// - c' = b
    /// - d' = c
    /// - e' = d + T1
    /// - f' = e
    /// - g' = f
    /// - h' = g
    fn eval_round_transition<AB: AirBuilder>(
        &self,
        builder: &mut AB,
        local: &[AB::Var],
        next: &[AB::Var],
    ) {
        // Verify next round's state matches current round's output
        // Note: This only applies when NOT the first round of next hash
        // (first round loads initial state H0, not previous round output)

        // For now, we'll add these constraints and handle the first round
        // via a selector flag in a more complete implementation

        // next.a == local.next_a (T1 + T2)
        builder.when_transition().assert_eq(
            next[Sha256Columns::A_LO],
            local[Sha256Columns::NEXT_A_LO],
        );
        builder.when_transition().assert_eq(
            next[Sha256Columns::A_HI],
            local[Sha256Columns::NEXT_A_HI],
        );

        // next.e == local.next_e (d + T1)
        builder.when_transition().assert_eq(
            next[Sha256Columns::E_LO],
            local[Sha256Columns::NEXT_E_LO],
        );
        builder.when_transition().assert_eq(
            next[Sha256Columns::E_HI],
            local[Sha256Columns::NEXT_E_HI],
        );

        // State rotation: b' = a, c' = b, etc.
        builder.when_transition().assert_eq(
            next[Sha256Columns::B_LO],
            local[Sha256Columns::A_LO],
        );
        builder.when_transition().assert_eq(
            next[Sha256Columns::B_HI],
            local[Sha256Columns::A_HI],
        );

        builder.when_transition().assert_eq(
            next[Sha256Columns::C_LO],
            local[Sha256Columns::B_LO],
        );
        builder.when_transition().assert_eq(
            next[Sha256Columns::C_HI],
            local[Sha256Columns::B_HI],
        );

        builder.when_transition().assert_eq(
            next[Sha256Columns::D_LO],
            local[Sha256Columns::C_LO],
        );
        builder.when_transition().assert_eq(
            next[Sha256Columns::D_HI],
            local[Sha256Columns::C_HI],
        );

        builder.when_transition().assert_eq(
            next[Sha256Columns::F_LO],
            local[Sha256Columns::E_LO],
        );
        builder.when_transition().assert_eq(
            next[Sha256Columns::F_HI],
            local[Sha256Columns::E_HI],
        );

        builder.when_transition().assert_eq(
            next[Sha256Columns::G_LO],
            local[Sha256Columns::F_LO],
        );
        builder.when_transition().assert_eq(
            next[Sha256Columns::G_HI],
            local[Sha256Columns::F_HI],
        );

        builder.when_transition().assert_eq(
            next[Sha256Columns::H_LO],
            local[Sha256Columns::G_LO],
        );
        builder.when_transition().assert_eq(
            next[Sha256Columns::H_HI],
            local[Sha256Columns::G_HI],
        );
    }

    /// Evaluate Σ1(e) constraints
    ///
    /// Σ1(e) = ROTR6(e) ⊕ ROTR11(e) ⊕ ROTR25(e)
    ///
    /// ## Implementation Plan
    ///
    /// **Phase 1**: ROTR constraints (using constraint_helpers::constrain_rotr)
    /// ```text
    /// // ROTR6(e)
    /// constrain_rotr(builder,
    ///     local[E_LO], local[E_HI],
    ///     local[SIGMA1_ROTR6_LO], local[SIGMA1_ROTR6_HI],
    ///     local[SIGMA1_ROTR6_Q_LO], local[SIGMA1_ROTR6_R_LO],
    ///     local[SIGMA1_ROTR6_Q_HI], local[SIGMA1_ROTR6_R_HI],
    ///     6
    /// );
    /// // Repeat for ROTR11, ROTR25
    /// ```
    ///
    /// **Phase 2**: XOR constraints (combining ROTR results)
    /// ```text
    /// // temp1 = ROTR6 ⊕ ROTR11
    /// constrain_xor16_decomposition(builder,
    ///     local[SIGMA1_ROTR6_LO], local[ROTR11_LO],
    ///     local[SIGMA1_XOR_TEMP1_LO], ...
    /// );
    /// // result = temp1 ⊕ ROTR25
    /// constrain_xor16_decomposition(builder,
    ///     local[SIGMA1_XOR_TEMP1_LO], local[ROTR25_LO],
    ///     local[SIGMA1_RESULT_LO], ...
    /// );
    /// ```
    ///
    /// **Note**: This requires extending the trace to include all auxiliary witnesses
    /// (q, r values, byte decompositions). Currently only final results are stored.
    fn eval_sigma1_constraints<AB: AirBuilder>(&self, _builder: &mut AB, _local: &[AB::Var]) {
        // TODO: Extend trace generation to include ROTR auxiliary witnesses
        // TODO: Add ROTR decomposition constraints using constraint_helpers::constrain_rotr
        // TODO: Add XOR constraints using constraint_helpers::constrain_xor16_decomposition
        // TODO: Add lookup arguments for range checks and byte-level operations
    }

    /// Evaluate Σ0(a) constraints
    ///
    /// Σ0(a) = ROTR2(a) ⊕ ROTR13(a) ⊕ ROTR22(a)
    fn eval_sigma0_constraints<AB: AirBuilder>(&self, _builder: &mut AB, _local: &[AB::Var]) {
        // TODO: Similar to sigma1, add ROTR + XOR constraints
    }

    /// Evaluate Ch(e,f,g) constraints
    ///
    /// Ch(e,f,g) = (e AND f) XOR (NOT e AND g)
    fn eval_ch_constraints<AB: AirBuilder>(&self, _builder: &mut AB, _local: &[AB::Var]) {
        // TODO: Add bitwise operation constraints
        // 1. AND operations via byte-level lookups
        // 2. NOT operations: out = 0xFFFF - in (for 16-bit limbs)
        // 3. XOR operations via byte-level lookups
    }

    /// Evaluate Maj(a,b,c) constraints
    ///
    /// Maj(a,b,c) = (a AND b) XOR (a AND c) XOR (b AND c)
    fn eval_maj_constraints<AB: AirBuilder>(&self, _builder: &mut AB, _local: &[AB::Var]) {
        // TODO: Similar to Ch, add bitwise operation constraints
    }

    /// Evaluate T1 computation constraints
    ///
    /// T1 = h + Σ1(e) + Ch(e,f,g) + K[t] + W[t]
    ///
    /// This involves multi-limb addition with normalization:
    /// 1. Sum all components (may overflow 16 bits)
    /// 2. Extract carry
    /// 3. Normalize to 16-bit limbs
    fn eval_t1_constraints<AB: AirBuilder>(&self, _builder: &mut AB, _local: &[AB::Var]) {
        // Verify T1 = h + Σ1(e) + Ch(e,f,g) + K[t] + W[t]
        // For now, basic sanity check that normalized T1 is stored

        // TODO: Add full multi-limb addition constraints
        // 1. Compute unnormalized sum
        // 2. Extract carry: unnorm = norm + carry * 2^16
        // 3. Range checks on norm and carry

        // In a complete implementation, we'd verify:
        // t1_unnorm_lo = h_lo + sigma1_lo + ch_lo + k_lo + w_lo
        // t1_norm_lo = t1_unnorm_lo mod 2^16
        // etc.

        // Placeholder for now - full implementation in next phase
    }

    /// Evaluate T2 computation constraints
    ///
    /// T2 = Σ0(a) + Maj(a,b,c)
    fn eval_t2_constraints<AB: AirBuilder>(&self, _builder: &mut AB, _local: &[AB::Var]) {
        // TODO: Similar to T1, add multi-limb addition + normalization constraints
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use p3_mersenne_31::Mersenne31;

    #[test]
    fn test_air_creation() {
        let air = Sha256ChipAir::new();
        assert_eq!(air.num_columns, 120);

        // Test BaseAir implementation
        use p3_air::BaseAir;
        assert_eq!(BaseAir::<Mersenne31>::width(&air), 120);
    }

    #[test]
    fn test_air_default() {
        let air = Sha256ChipAir::default();
        assert_eq!(air.num_columns, 120);
    }

    // TODO: Add constraint evaluation tests once constraints are fully implemented
    // These would:
    // 1. Generate a valid SHA-256 trace
    // 2. Evaluate constraints on the trace
    // 3. Verify all constraints evaluate to zero
}
