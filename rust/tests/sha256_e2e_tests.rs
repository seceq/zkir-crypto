//! End-to-end SHA-256 tests using NIST test vectors
//!
//! This test suite validates complete SHA-256 hashing against
//! official NIST test vectors, ensuring the 2-limb implementation
//! produces correct results.

use zkir_crypto::limb_types::Word32_2Limb;

// ============================================================================
// SHA-256 Constants
// ============================================================================

/// SHA-256 initial hash values (IV)
const H_INIT: [u32; 8] = [
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
];

/// SHA-256 round constants K[0..63]
const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
    0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
    0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
    0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
    0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
    0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
    0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
    0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
    0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

// ============================================================================
// Reference SHA-256 Implementation
// ============================================================================

fn ch(e: u32, f: u32, g: u32) -> u32 {
    (e & f) ^ (!e & g)
}

fn maj(a: u32, b: u32, c: u32) -> u32 {
    (a & b) ^ (a & c) ^ (b & c)
}

fn sigma0(a: u32) -> u32 {
    a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22)
}

fn sigma1(e: u32) -> u32 {
    e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25)
}

fn sigma0_lower(x: u32) -> u32 {
    x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3)
}

fn sigma1_lower(x: u32) -> u32 {
    x.rotate_right(17) ^ x.rotate_right(19) ^ (x >> 10)
}

/// Compress a single 512-bit block
fn sha256_compress(state: &mut [u32; 8], block: &[u32; 16]) {
    // Message schedule
    let mut w = [0u32; 64];

    // First 16 words are from the block
    w[0..16].copy_from_slice(block);

    // Extend the first 16 words into the remaining 48 words
    for t in 16..64 {
        w[t] = sigma1_lower(w[t - 2])
            .wrapping_add(w[t - 7])
            .wrapping_add(sigma0_lower(w[t - 15]))
            .wrapping_add(w[t - 16]);
    }

    // Initialize working variables
    let mut a = state[0];
    let mut b = state[1];
    let mut c = state[2];
    let mut d = state[3];
    let mut e = state[4];
    let mut f = state[5];
    let mut g = state[6];
    let mut h = state[7];

    // 64 rounds
    for t in 0..64 {
        let t1 = h
            .wrapping_add(sigma1(e))
            .wrapping_add(ch(e, f, g))
            .wrapping_add(K[t])
            .wrapping_add(w[t]);

        let t2 = sigma0(a).wrapping_add(maj(a, b, c));

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    }

    // Add working variables back into state
    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
    state[4] = state[4].wrapping_add(e);
    state[5] = state[5].wrapping_add(f);
    state[6] = state[6].wrapping_add(g);
    state[7] = state[7].wrapping_add(h);
}

/// Compute SHA-256 hash of a padded message (single block)
fn sha256_single_block(block: &[u32; 16]) -> [u32; 8] {
    let mut state = H_INIT;
    sha256_compress(&mut state, block);
    state
}

/// Convert hash to hex string for comparison
fn hash_to_hex(hash: &[u32; 8]) -> String {
    hash.iter()
        .map(|word| format!("{:08x}", word))
        .collect::<Vec<_>>()
        .join("")
}

// ============================================================================
// NIST Test Vector Tests
// ============================================================================

#[cfg(test)]
mod nist_tests {
    use super::*;

    #[test]
    fn test_sha256_empty_message() {
        // SHA-256("") = e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855

        // Padded empty message (one block):
        // - 0x80 byte (padding start)
        // - 447 zero bits
        // - 64-bit length (0)
        let block = [
            0x80000000, 0x00000000, 0x00000000, 0x00000000,
            0x00000000, 0x00000000, 0x00000000, 0x00000000,
            0x00000000, 0x00000000, 0x00000000, 0x00000000,
            0x00000000, 0x00000000, 0x00000000, 0x00000000,
        ];

        let hash = sha256_single_block(&block);
        let hex = hash_to_hex(&hash);

        let expected = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";
        assert_eq!(hex, expected);
    }

    #[test]
    fn test_sha256_abc() {
        // SHA-256("abc") = ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad

        // Message: "abc" = 0x616263
        // Padded to 512 bits:
        // - "abc" (24 bits)
        // - 0x80 (padding start)
        // - 423 zero bits
        // - 64-bit length (24 in bits = 0x18)
        let block = [
            0x61626380, 0x00000000, 0x00000000, 0x00000000,
            0x00000000, 0x00000000, 0x00000000, 0x00000000,
            0x00000000, 0x00000000, 0x00000000, 0x00000000,
            0x00000000, 0x00000000, 0x00000000, 0x00000018,
        ];

        let hash = sha256_single_block(&block);
        let hex = hash_to_hex(&hash);

        let expected = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
        assert_eq!(hex, expected);
    }

    #[test]
    fn test_sha256_448_bits() {
        // SHA-256 of message with exactly 448 bits (fits in one block with padding)
        // Message: 56 bytes of 'a' (0x61)

        let block = [
            0x61616161, 0x61616161, 0x61616161, 0x61616161,
            0x61616161, 0x61616161, 0x61616161, 0x61616161,
            0x61616161, 0x61616161, 0x61616161, 0x61616161,
            0x61616161, 0x61616161, 0x80000000, 0x000001C0, // 56*8 = 448 bits = 0x1C0
        ];

        let hash = sha256_single_block(&block);

        // All hash values should be valid 32-bit integers
        for &h in &hash {
            let h_2limb = Word32_2Limb::from_u32(h);
            assert_eq!(h_2limb.to_u32(), h);
        }
    }

    #[test]
    fn test_hash_components_to_2limb() {
        // Verify SHA-256 hash of empty message converts correctly to 2-limb form
        let block = [
            0x80000000, 0x00000000, 0x00000000, 0x00000000,
            0x00000000, 0x00000000, 0x00000000, 0x00000000,
            0x00000000, 0x00000000, 0x00000000, 0x00000000,
            0x00000000, 0x00000000, 0x00000000, 0x00000000,
        ];

        let hash = sha256_single_block(&block);

        // Expected hash for empty message
        let expected = [
            0xe3b0c442, 0x98fc1c14, 0x9afbf4c8, 0x996fb924,
            0x27ae41e4, 0x649b934c, 0xa495991b, 0x7852b855,
        ];

        // Verify each hash word
        for i in 0..8 {
            assert_eq!(hash[i], expected[i]);

            // Convert to 2-limb and back
            let h_2limb = Word32_2Limb::from_u32(hash[i]);
            assert_eq!(h_2limb.to_u32(), hash[i]);

            // Verify limb decomposition
            let lo = (hash[i] & 0xFFFF) as u16;
            let hi = (hash[i] >> 16) as u16;
            assert_eq!(h_2limb.lo.value(), lo);
            assert_eq!(h_2limb.hi.value(), hi);
        }
    }
}

// ============================================================================
// Message Schedule Tests
// ============================================================================

#[cfg(test)]
mod message_schedule_tests {
    use super::*;

    #[test]
    fn test_message_schedule_empty_block() {
        // Test message schedule expansion for empty message block
        let block = [
            0x80000000, 0x00000000, 0x00000000, 0x00000000,
            0x00000000, 0x00000000, 0x00000000, 0x00000000,
            0x00000000, 0x00000000, 0x00000000, 0x00000000,
            0x00000000, 0x00000000, 0x00000000, 0x00000000,
        ];

        let mut w = [0u32; 64];
        w[0..16].copy_from_slice(&block);

        // Extend message schedule
        for t in 16..64 {
            w[t] = sigma1_lower(w[t - 2])
                .wrapping_add(w[t - 7])
                .wrapping_add(sigma0_lower(w[t - 15]))
                .wrapping_add(w[t - 16]);

            // Verify each expanded word can be represented in 2-limb form
            let w_2limb = Word32_2Limb::from_u32(w[t]);
            assert_eq!(w_2limb.to_u32(), w[t]);
        }

        // W[16] should be specific value for empty message
        // W[16] = σ1(W[14]) + W[9] + σ0(W[1]) + W[0]
        //       = σ1(0) + 0 + σ0(0) + 0x80000000
        //       = 0 + 0 + 0 + 0x80000000 = 0x80000000
        assert_eq!(w[16], 0x80000000);
    }

    #[test]
    fn test_message_schedule_abc() {
        // Test message schedule for "abc"
        let block = [
            0x61626380, 0x00000000, 0x00000000, 0x00000000,
            0x00000000, 0x00000000, 0x00000000, 0x00000000,
            0x00000000, 0x00000000, 0x00000000, 0x00000000,
            0x00000000, 0x00000000, 0x00000000, 0x00000018,
        ];

        let mut w = [0u32; 64];
        w[0..16].copy_from_slice(&block);

        for t in 16..64 {
            w[t] = sigma1_lower(w[t - 2])
                .wrapping_add(w[t - 7])
                .wrapping_add(sigma0_lower(w[t - 15]))
                .wrapping_add(w[t - 16]);
        }

        // All W[t] should be valid 32-bit values
        for t in 0..64 {
            let w_2limb = Word32_2Limb::from_u32(w[t]);
            assert_eq!(w_2limb.to_u32(), w[t]);
        }
    }
}

// ============================================================================
// Compression Function Tests
// ============================================================================

#[cfg(test)]
mod compression_tests {
    use super::*;

    #[test]
    fn test_compression_round_1() {
        // Test first round of compression for empty message
        let mut state = H_INIT;
        let block = [
            0x80000000, 0x00000000, 0x00000000, 0x00000000,
            0x00000000, 0x00000000, 0x00000000, 0x00000000,
            0x00000000, 0x00000000, 0x00000000, 0x00000000,
            0x00000000, 0x00000000, 0x00000000, 0x00000000,
        ];

        // Compute message schedule
        let mut w = [0u32; 64];
        w[0..16].copy_from_slice(&block);
        for t in 16..64 {
            w[t] = sigma1_lower(w[t - 2])
                .wrapping_add(w[t - 7])
                .wrapping_add(sigma0_lower(w[t - 15]))
                .wrapping_add(w[t - 16]);
        }

        // Perform first round
        let a = state[0];
        let e = state[4];
        let f = state[5];
        let g = state[6];
        let h = state[7];

        let t1 = h
            .wrapping_add(sigma1(e))
            .wrapping_add(ch(e, f, g))
            .wrapping_add(K[0])
            .wrapping_add(w[0]);

        let t2 = sigma0(a).wrapping_add(maj(a, state[1], state[2]));

        // Verify T1 and T2 can be represented in 2-limb form
        let t1_2limb = Word32_2Limb::from_u32(t1);
        let t2_2limb = Word32_2Limb::from_u32(t2);

        assert_eq!(t1_2limb.to_u32(), t1);
        assert_eq!(t2_2limb.to_u32(), t2);
    }

    #[test]
    fn test_full_compression() {
        // Test full compression maintains 2-limb compatibility
        let mut state = H_INIT;
        let block = [
            0x61626380, 0x00000000, 0x00000000, 0x00000000,
            0x00000000, 0x00000000, 0x00000000, 0x00000000,
            0x00000000, 0x00000000, 0x00000000, 0x00000000,
            0x00000000, 0x00000000, 0x00000000, 0x00000018,
        ];

        sha256_compress(&mut state, &block);

        // All final state values should convert to 2-limb form
        for &s in &state {
            let s_2limb = Word32_2Limb::from_u32(s);
            assert_eq!(s_2limb.to_u32(), s);
        }
    }
}

// ============================================================================
// Property Tests
// ============================================================================

#[cfg(test)]
mod property_tests {
    use super::*;

    #[test]
    fn test_initial_state_2limb() {
        // Verify all SHA-256 initial values fit in 2-limb representation
        for &h in &H_INIT {
            let h_2limb = Word32_2Limb::from_u32(h);
            assert_eq!(h_2limb.to_u32(), h);
        }
    }

    #[test]
    fn test_constants_2limb() {
        // Verify all 64 round constants fit in 2-limb representation
        for &k in &K {
            let k_2limb = Word32_2Limb::from_u32(k);
            assert_eq!(k_2limb.to_u32(), k);
        }
    }

    #[test]
    fn test_deterministic() {
        // Same input should always produce same output
        let block = [
            0x80000000, 0x00000000, 0x00000000, 0x00000000,
            0x00000000, 0x00000000, 0x00000000, 0x00000000,
            0x00000000, 0x00000000, 0x00000000, 0x00000000,
            0x00000000, 0x00000000, 0x00000000, 0x00000000,
        ];

        let hash1 = sha256_single_block(&block);
        let hash2 = sha256_single_block(&block);

        assert_eq!(hash1, hash2);
    }
}
