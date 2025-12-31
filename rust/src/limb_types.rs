//! 2-Limb Representation Types for SHA-256 over Mersenne31
//!
//! This module provides types for representing 32-bit SHA-256 values
//! as two 16-bit limbs that fit within the Mersenne31 field (2^31 - 1).

/// 16-bit limb that fits comfortably in Mersenne31 field
///
/// The Mersenne31 field has modulus p = 2^31 - 1 = 2,147,483,647.
/// A 16-bit limb has maximum value 2^16 - 1 = 65,535, which is well
/// within the field, leaving 14 bits of headroom for accumulations.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Limb16(pub u16);

impl Limb16 {
    /// Maximum value for a 16-bit limb
    pub const MAX: u16 = 0xFFFF;

    /// Maximum value as Limb16
    pub const MAX_LIMB: Self = Self(Self::MAX);

    /// Zero limb
    pub const ZERO: Self = Self(0);

    /// Create a new limb from a u16 value
    #[inline]
    pub const fn new(value: u16) -> Self {
        Self(value)
    }

    /// Get the value as u64 (for field operations)
    #[inline]
    pub const fn as_u64(self) -> u64 {
        self.0 as u64
    }

    /// Get the value as u32
    #[inline]
    pub const fn as_u32(self) -> u32 {
        self.0 as u32
    }

    /// Get the underlying u16 value
    #[inline]
    pub const fn value(self) -> u16 {
        self.0
    }

    /// Get the low byte (bits 0-7)
    #[inline]
    pub const fn low_byte(self) -> u8 {
        (self.0 & 0xFF) as u8
    }

    /// Get the high byte (bits 8-15)
    #[inline]
    pub const fn high_byte(self) -> u8 {
        (self.0 >> 8) as u8
    }
}

impl From<u16> for Limb16 {
    fn from(value: u16) -> Self {
        Self(value)
    }
}

impl From<Limb16> for u16 {
    fn from(limb: Limb16) -> u16 {
        limb.0
    }
}

impl From<Limb16> for u32 {
    fn from(limb: Limb16) -> u32 {
        limb.0 as u32
    }
}

impl From<Limb16> for u64 {
    fn from(limb: Limb16) -> u64 {
        limb.0 as u64
    }
}

/// 32-bit word represented as two 16-bit limbs
///
/// Decomposition: x = lo + hi * 2^16
/// where:
/// - lo contains bits 0-15
/// - hi contains bits 16-31
///
/// This representation allows us to work with 32-bit SHA-256 values
/// in the Mersenne31 field while maintaining 14 bits of headroom
/// for deferred range checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Word32_2Limb {
    /// Low limb (bits 0-15)
    pub lo: Limb16,
    /// High limb (bits 16-31)
    pub hi: Limb16,
}

impl Word32_2Limb {
    /// Create a Word32_2Limb from a u32 value
    ///
    /// # Examples
    /// ```
    /// # use zkir_crypto::limb_types::Word32_2Limb;
    /// let word = Word32_2Limb::from_u32(0xABCD1234);
    /// assert_eq!(word.lo.value(), 0x1234);
    /// assert_eq!(word.hi.value(), 0xABCD);
    /// ```
    #[inline]
    pub const fn from_u32(value: u32) -> Self {
        Self {
            lo: Limb16((value & 0xFFFF) as u16),
            hi: Limb16((value >> 16) as u16),
        }
    }

    /// Convert back to u32
    ///
    /// # Examples
    /// ```
    /// # use zkir_crypto::limb_types::Word32_2Limb;
    /// let original = 0xABCD1234_u32;
    /// let word = Word32_2Limb::from_u32(original);
    /// assert_eq!(word.to_u32(), original);
    /// ```
    #[inline]
    pub const fn to_u32(self) -> u32 {
        (self.lo.0 as u32) | ((self.hi.0 as u32) << 16)
    }

    /// Create from individual limb values
    #[inline]
    pub const fn from_limbs(lo: u16, hi: u16) -> Self {
        Self {
            lo: Limb16(lo),
            hi: Limb16(hi),
        }
    }

    /// Create from Limb16 values
    #[inline]
    pub const fn from_limb16(lo: Limb16, hi: Limb16) -> Self {
        Self { lo, hi }
    }

    /// Zero word
    pub const ZERO: Self = Self {
        lo: Limb16::ZERO,
        hi: Limb16::ZERO,
    };

    /// Maximum value (0xFFFFFFFF)
    pub const MAX: Self = Self {
        lo: Limb16::MAX_LIMB,
        hi: Limb16::MAX_LIMB,
    };

    /// Decompose into 4 bytes (for 8-bit operations)
    pub const fn to_bytes(self) -> [u8; 4] {
        [
            self.lo.low_byte(),
            self.lo.high_byte(),
            self.hi.low_byte(),
            self.hi.high_byte(),
        ]
    }

    /// Create from 4 bytes
    pub const fn from_bytes(bytes: [u8; 4]) -> Self {
        Self {
            lo: Limb16((bytes[0] as u16) | ((bytes[1] as u16) << 8)),
            hi: Limb16((bytes[2] as u16) | ((bytes[3] as u16) << 8)),
        }
    }
}

impl From<u32> for Word32_2Limb {
    fn from(value: u32) -> Self {
        Self::from_u32(value)
    }
}

impl From<Word32_2Limb> for u32 {
    fn from(word: Word32_2Limb) -> u32 {
        word.to_u32()
    }
}

impl std::fmt::Display for Word32_2Limb {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "0x{:08x}", self.to_u32())
    }
}

impl std::fmt::LowerHex for Word32_2Limb {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:08x}", self.to_u32())
    }
}

impl std::fmt::UpperHex for Word32_2Limb {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:08X}", self.to_u32())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_limb16_basic() {
        let limb = Limb16::new(0x1234);
        assert_eq!(limb.value(), 0x1234);
        assert_eq!(limb.as_u64(), 0x1234_u64);
    }

    #[test]
    fn test_limb16_bytes() {
        let limb = Limb16::new(0xABCD);
        assert_eq!(limb.low_byte(), 0xCD);
        assert_eq!(limb.high_byte(), 0xAB);
    }

    #[test]
    fn test_word32_roundtrip() {
        let test_cases = [
            0x00000000_u32,
            0xFFFFFFFF_u32,
            0x12345678_u32,
            0xABCD1234_u32,
            0x6A09E667_u32, // SHA-256 H[0]
            0xBB67AE85_u32, // SHA-256 H[1]
        ];

        for &original in &test_cases {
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
    fn test_word32_limb_extraction() {
        let word = Word32_2Limb::from_u32(0xABCD1234);
        assert_eq!(word.lo.value(), 0x1234);
        assert_eq!(word.hi.value(), 0xABCD);
    }

    #[test]
    fn test_word32_from_limbs() {
        let word = Word32_2Limb::from_limbs(0x1234, 0xABCD);
        assert_eq!(word.to_u32(), 0xABCD1234);
    }

    #[test]
    fn test_word32_bytes() {
        let word = Word32_2Limb::from_u32(0xABCD1234);
        let bytes = word.to_bytes();
        assert_eq!(bytes, [0x34, 0x12, 0xCD, 0xAB]);

        let reconstructed = Word32_2Limb::from_bytes(bytes);
        assert_eq!(reconstructed, word);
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
