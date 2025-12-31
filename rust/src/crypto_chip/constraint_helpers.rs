//! Helper functions for constraint evaluation
//!
//! Common patterns used across multiple constraint types.

use p3_air::AirBuilder;
use p3_field::FieldAlgebra;

/// ROTR-n constraint helper
///
/// Verifies the ROTR (rotate right) operation for 2-limb representation.
///
/// Given input (in_lo, in_hi) and rotation amount n:
/// 1. Decompose each limb: in_lo = q_lo * 2^n + r_lo, in_hi = q_hi * 2^n + r_hi
/// 2. Recombine: out_lo = r_hi * 2^(16-n) + q_lo, out_hi = r_lo * 2^(16-n) + q_hi
/// 3. Range checks: r < 2^n, q < 2^(16-n) (via lookups, not implemented here)
///
/// # Arguments
///
/// * `builder` - AIR builder for adding constraints
/// * `in_lo` - Low limb of input
/// * `in_hi` - High limb of input
/// * `out_lo` - Low limb of output
/// * `out_hi` - High limb of output
/// * `q_lo` - Quotient of in_lo / 2^n (auxiliary witness)
/// * `r_lo` - Remainder of in_lo % 2^n (auxiliary witness)
/// * `q_hi` - Quotient of in_hi / 2^n (auxiliary witness)
/// * `r_hi` - Remainder of in_hi % 2^n (auxiliary witness)
/// * `n` - Rotation amount (bits)
pub fn constrain_rotr<AB: AirBuilder>(
    builder: &mut AB,
    in_lo: AB::Expr,
    in_hi: AB::Expr,
    out_lo: AB::Expr,
    out_hi: AB::Expr,
    q_lo: AB::Expr,
    r_lo: AB::Expr,
    q_hi: AB::Expr,
    r_hi: AB::Expr,
    n: u32,
) {
    let shift = AB::Expr::from(AB::F::from_canonical_u32(1 << n)); // 2^n
    let shift_back = AB::Expr::from(AB::F::from_canonical_u32(1 << (16 - n))); // 2^(16-n)

    // Decomposition constraints: in = q * 2^n + r
    builder.assert_eq(in_lo.clone(), q_lo.clone() * shift.clone() + r_lo.clone());
    builder.assert_eq(in_hi.clone(), q_hi.clone() * shift + r_hi.clone());

    // Recombination constraints: out = r_opposite * 2^(16-n) + q
    builder.assert_eq(out_lo, r_hi * shift_back.clone() + q_lo);
    builder.assert_eq(out_hi, r_lo * shift_back + q_hi);

    // Note: Range checks (r < 2^n, q < 2^(16-n)) are enforced via lookup tables
    // in the full prover system, not here in the AIR constraints
}

/// XOR constraint helper (via byte-level lookup)
///
/// For 16-bit limbs, XOR is computed byte-by-byte:
/// - Decompose: limb = lo_byte + hi_byte * 256
/// - Lookup: xor_byte = XOR_TABLE[a_byte][b_byte]
/// - Recombine: out = xor_lo_byte + xor_hi_byte * 256
///
/// This function only enforces the decomposition/recombination.
/// The actual byte-level XOR lookup is handled separately.
///
/// # Arguments
///
/// * `builder` - AIR builder
/// * `a_limb` - First input limb
/// * `b_limb` - Second input limb
/// * `out_limb` - Output XOR result limb
/// * `a_lo_byte` - Low byte of a (auxiliary)
/// * `a_hi_byte` - High byte of a (auxiliary)
/// * `b_lo_byte` - Low byte of b (auxiliary)
/// * `b_hi_byte` - High byte of b (auxiliary)
/// * `out_lo_byte` - Low byte of output (auxiliary)
/// * `out_hi_byte` - High byte of output (auxiliary)
pub fn constrain_xor16_decomposition<AB: AirBuilder>(
    builder: &mut AB,
    a_limb: AB::Expr,
    b_limb: AB::Expr,
    out_limb: AB::Expr,
    a_lo_byte: AB::Expr,
    a_hi_byte: AB::Expr,
    b_lo_byte: AB::Expr,
    b_hi_byte: AB::Expr,
    out_lo_byte: AB::Expr,
    out_hi_byte: AB::Expr,
) {
    let byte_shift = AB::Expr::from(AB::F::from_canonical_u32(256));

    // Decomposition: limb = lo_byte + hi_byte * 256
    builder.assert_eq(
        a_limb,
        a_lo_byte + a_hi_byte * byte_shift.clone(),
    );
    builder.assert_eq(
        b_limb,
        b_lo_byte + b_hi_byte * byte_shift.clone(),
    );

    // Recombination: out = out_lo_byte + out_hi_byte * 256
    builder.assert_eq(
        out_limb,
        out_lo_byte + out_hi_byte * byte_shift,
    );

    // Note: The actual byte-level XOR lookups:
    //   out_lo_byte == XOR_TABLE[a_lo_byte][b_lo_byte]
    //   out_hi_byte == XOR_TABLE[a_hi_byte][b_hi_byte]
    // are enforced via lookup arguments in the prover, not here
}

/// AND constraint helper (similar to XOR)
pub fn constrain_and16_decomposition<AB: AirBuilder>(
    builder: &mut AB,
    a_limb: AB::Expr,
    b_limb: AB::Expr,
    out_limb: AB::Expr,
    a_lo_byte: AB::Expr,
    a_hi_byte: AB::Expr,
    b_lo_byte: AB::Expr,
    b_hi_byte: AB::Expr,
    out_lo_byte: AB::Expr,
    out_hi_byte: AB::Expr,
) {
    // Same decomposition/recombination as XOR
    // Only difference is the lookup table (AND vs XOR)
    constrain_xor16_decomposition(
        builder,
        a_limb,
        b_limb,
        out_limb,
        a_lo_byte,
        a_hi_byte,
        b_lo_byte,
        b_hi_byte,
        out_lo_byte,
        out_hi_byte,
    );
}

/// NOT constraint helper
///
/// For 16-bit limbs: NOT(x) = 0xFFFF - x
///
/// # Arguments
///
/// * `builder` - AIR builder
/// * `in_limb` - Input limb
/// * `out_limb` - Output NOT result
pub fn constrain_not16<AB: AirBuilder>(
    builder: &mut AB,
    in_limb: AB::Expr,
    out_limb: AB::Expr,
) {
    let all_ones = AB::Expr::from(AB::F::from_canonical_u32(0xFFFF));
    builder.assert_eq(out_limb, all_ones - in_limb);
}

/// Normalization constraint helper
///
/// Extracts carry from unnormalized limb addition:
/// unnorm = norm + carry * 2^16
///
/// # Arguments
///
/// * `builder` - AIR builder
/// * `unnorm` - Unnormalized value (may exceed 16 bits)
/// * `norm` - Normalized value (must be 16-bit)
/// * `carry` - Extracted carry
pub fn constrain_normalize16<AB: AirBuilder>(
    builder: &mut AB,
    unnorm: AB::Expr,
    norm: AB::Expr,
    carry: AB::Expr,
) {
    let limb_modulus = AB::Expr::from(AB::F::from_canonical_u32(1 << 16));
    builder.assert_eq(unnorm, norm + carry * limb_modulus);

    // Note: Range checks (norm < 2^16, carry reasonable) enforced via lookups
}

#[cfg(test)]
mod tests {
    // Tests would verify these helpers produce correct constraints
    // For now, they're validated by integration tests in constraints.rs
}
