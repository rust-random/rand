// Copyright 2018 Developers of the Rand project.
//
// Licensed under the Apache License, Version 2.0 <LICENSE-APACHE or
// https://www.apache.org/licenses/LICENSE-2.0> or the MIT license
// <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your
// option. This file may not be copied, modified, or distributed
// except according to those terms.

use core::convert::Infallible;
use rand_core::{SeedableRng, TryRng, utils};
#[cfg(feature = "serde")]
use serde::{Deserialize, Serialize};

/// A xoshiro128++ random number generator.
///
/// The xoshiro128++ algorithm is not suitable for cryptographic purposes, but
/// is very fast and has excellent statistical properties.
///
/// The algorithm used here is translated from [the `xoshiro128plusplus.c`
/// reference source code](https://xoshiro.di.unimi.it/xoshiro128plusplus.c) by
/// David Blackman and Sebastiano Vigna.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
pub struct Xoshiro128PlusPlus {
    s: [u32; 4],
}

impl SeedableRng for Xoshiro128PlusPlus {
    type Seed = [u8; 16];

    /// Create a new `Xoshiro128PlusPlus`.  If `seed` is entirely 0, it will be
    /// mapped to a different seed.
    #[inline]
    fn from_seed(seed: [u8; 16]) -> Xoshiro128PlusPlus {
        let state = utils::read_words(&seed);
        // Check for zero on aligned integers for better code generation.
        // Furthermore, seed_from_u64(0) will expand to a constant when optimized.
        if state.iter().all(|&x| x == 0) {
            return Self::seed_from_u64(0);
        }
        Xoshiro128PlusPlus { s: state }
    }

    /// Create a new `Xoshiro128PlusPlus` from a `u64` seed.
    ///
    /// This uses the SplitMix64 generator internally.
    #[inline]
    fn seed_from_u64(mut state: u64) -> Self {
        const PHI: u64 = 0x9e3779b97f4a7c15;
        let mut s = [0; 4];
        for i in s.chunks_exact_mut(2) {
            state = state.wrapping_add(PHI);
            let mut z = state;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
            z = z ^ (z >> 31);
            i[0] = z as u32;
            i[1] = (z >> 32) as u32;
        }
        // By using a non-zero PHI we are guaranteed to generate a non-zero state
        // Thus preventing a recursion between from_seed and seed_from_u64.
        debug_assert_ne!(s, [0; 4]);
        Xoshiro128PlusPlus { s }
    }
}

impl TryRng for Xoshiro128PlusPlus {
    type Error = Infallible;

    #[inline]
    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        let res = self.s[0]
            .wrapping_add(self.s[3])
            .rotate_left(7)
            .wrapping_add(self.s[0]);

        let t = self.s[1] << 9;

        self.s[2] ^= self.s[0];
        self.s[3] ^= self.s[1];
        self.s[1] ^= self.s[2];
        self.s[0] ^= self.s[3];

        self.s[2] ^= t;

        self.s[3] = self.s[3].rotate_left(11);

        Ok(res)
    }

    #[inline]
    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        utils::next_u64_via_u32(self)
    }

    #[inline]
    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Infallible> {
        #[cfg(all(
            target_arch = "x86_64",
            not(miri),
            any(target_feature = "avx2", feature = "std")
        ))]
        if dst.len() >= avx2::MIN_BYTES {
            return avx2::fill_bytes_and_tail(self, dst);
        }
        utils::fill_bytes_via_next_word(dst, || self.try_next_u32())
    }
}

#[cfg(all(
    target_arch = "x86_64",
    not(miri),
    any(target_feature = "avx2", feature = "std")
))]
#[allow(unused_unsafe)] // Value-only AVX2 intrinsics require `unsafe` on MSRV 1.85.
mod avx2 {
    use core::arch::x86_64::{
        __m128i, __m256i, _mm_storeu_si128, _mm256_add_epi32, _mm256_and_si256,
        _mm256_castsi256_si128, _mm256_extract_epi32, _mm256_extracti128_si256, _mm256_loadu_si256,
        _mm256_or_si256, _mm256_set_epi32, _mm256_set1_epi32, _mm256_slli_epi32, _mm256_srai_epi32,
        _mm256_srli_epi32, _mm256_unpackhi_epi32, _mm256_unpackhi_epi64, _mm256_unpacklo_epi32,
        _mm256_unpacklo_epi64, _mm256_xor_si256,
    };

    const B_SMALL: usize = 128;
    const B_LARGE: usize = 256;
    const SMALL_BYTES: usize = 8 * B_SMALL * 4;
    const LARGE_BYTES: usize = 8 * B_LARGE * 4;
    pub(super) const MIN_BYTES: usize = SMALL_BYTES;

    // Bit-reversed GF(2) jump polynomials x^(k*B) mod P(x) for xoshiro128++'s linear
    // transition matrix (characteristic polynomial P(x) of degree 128 over GF(2)).
    // Each row w in 0..4 packs [0, rev(poly_1B[w]), ..., rev(poly_7B[w])] so MSB-first
    // shifts via `vpaddd` + `vpsrad` advance 7 lanes from the current state in parallel.
    const JUMP_128: [[u32; 8]; 4] = [
        [
            0, 0x803f187b, 0xea88bd1e, 0xc5ddb306, 0x592fd0de, 0x7d99dea2, 0x3f2bf14e, 0xed4f2491,
        ],
        [
            0, 0x6db912d8, 0x8605112d, 0x860dc48b, 0xc2ef4a82, 0x5ff55a83, 0xbf9ccecf, 0xa3333540,
        ],
        [
            0, 0x8d2a4600, 0x445009ee, 0xda6f5e63, 0xd9b18822, 0x67c1c5b3, 0x0db544fb, 0x3837d120,
        ],
        [
            0, 0x45a63f00, 0xdf2c1670, 0xcb3229a3, 0x6c2d4b1c, 0x2e935885, 0x8d365036, 0xaee1402e,
        ],
    ];

    // 8 KiB blocks (stride 1024 B) avoid 4 KiB L1D set aliasing across the 8 write streams.
    const JUMP_256: [[u32; 8]; 4] = [
        [
            0, 0xea88bd1e, 0x592fd0de, 0x3f2bf14e, 0x8d905a21, 0xe7df6e65, 0x76ae2343, 0x9a438c6a,
        ],
        [
            0, 0x8605112d, 0xc2ef4a82, 0xbf9ccecf, 0x85d2ad29, 0xa9828630, 0xab1a5457, 0x3b933149,
        ],
        [
            0, 0x445009ee, 0xd9b18822, 0x0db544fb, 0x67595c0a, 0x15a05782, 0x7926e3b9, 0xe041f63e,
        ],
        [
            0, 0xdf2c1670, 0x6c2d4b1c, 0x8d365036, 0xff255efa, 0xe4dfca2b, 0x73de4e4c, 0x50a9b49f,
        ],
    ];

    #[inline]
    fn has_avx2() -> bool {
        #[cfg(target_feature = "avx2")]
        {
            true
        }
        #[cfg(all(not(target_feature = "avx2"), feature = "std"))]
        {
            std::arch::is_x86_feature_detected!("avx2")
        }
    }

    #[inline(never)]
    pub(super) fn fill_bytes_and_tail(
        rng: &mut super::Xoshiro128PlusPlus,
        mut dst: &mut [u8],
    ) -> Result<(), super::Infallible> {
        if has_avx2() {
            // SAFETY: `has_avx2()` guarantees AVX2 support on the executing x86_64 CPU.
            unsafe {
                while dst.len() >= LARGE_BYTES {
                    let (chunk, rest) = dst.split_at_mut(LARGE_BYTES);
                    fill_8lane_block(&mut rng.s, chunk, B_LARGE, &JUMP_256);
                    dst = rest;
                }
                if dst.len() >= SMALL_BYTES {
                    let (chunk, rest) = dst.split_at_mut(SMALL_BYTES);
                    fill_8lane_block(&mut rng.s, chunk, B_SMALL, &JUMP_128);
                    dst = rest;
                }
            }
        }
        super::utils::fill_bytes_via_next_word(dst, || super::TryRng::try_next_u32(rng))
    }

    #[inline]
    #[target_feature(enable = "avx2")]
    unsafe fn step_state(s0: &mut __m256i, s1: &mut __m256i, s2: &mut __m256i, s3: &mut __m256i) {
        // SAFETY: Caller ensures AVX2 is available via `#[target_feature(enable = "avx2")]`.
        unsafe {
            let t = _mm256_slli_epi32::<9>(*s1);
            *s2 = _mm256_xor_si256(*s2, *s0);
            *s3 = _mm256_xor_si256(*s3, *s1);
            *s1 = _mm256_xor_si256(*s1, *s2);
            *s0 = _mm256_xor_si256(*s0, *s3);
            *s2 = _mm256_xor_si256(*s2, t);
            *s3 = _mm256_or_si256(_mm256_slli_epi32::<11>(*s3), _mm256_srli_epi32::<21>(*s3));
        }
    }

    #[inline]
    #[target_feature(enable = "avx2")]
    unsafe fn step_u32x8(
        s0: &mut __m256i,
        s1: &mut __m256i,
        s2: &mut __m256i,
        s3: &mut __m256i,
    ) -> __m256i {
        // SAFETY: Caller ensures AVX2 is available via `#[target_feature(enable = "avx2")]`.
        unsafe {
            let sum = _mm256_add_epi32(*s0, *s3);
            let rot = _mm256_or_si256(_mm256_slli_epi32::<7>(sum), _mm256_srli_epi32::<25>(sum));
            let res = _mm256_add_epi32(rot, *s0);
            step_state(s0, s1, s2, s3);
            res
        }
    }

    #[inline]
    #[target_feature(enable = "avx2")]
    unsafe fn jump7_lanes(
        state: [u32; 4],
        polys: &[[u32; 8]; 4],
    ) -> (__m256i, __m256i, __m256i, __m256i) {
        // SAFETY: Caller ensures AVX2 is available; `polys[w]` has 8 `u32`s (32 bytes).
        unsafe {
            let mut v0 = _mm256_set1_epi32(state[0] as i32);
            let mut v1 = _mm256_set1_epi32(state[1] as i32);
            let mut v2 = _mm256_set1_epi32(state[2] as i32);
            let mut v3 = _mm256_set1_epi32(state[3] as i32);

            // Lane 0 keeps the unjumped state; lanes 1..7 accumulate jump polynomials.
            let mut a0 = _mm256_set_epi32(0, 0, 0, 0, 0, 0, 0, state[0] as i32);
            let mut a1 = _mm256_set_epi32(0, 0, 0, 0, 0, 0, 0, state[1] as i32);
            let mut a2 = _mm256_set_epi32(0, 0, 0, 0, 0, 0, 0, state[2] as i32);
            let mut a3 = _mm256_set_epi32(0, 0, 0, 0, 0, 0, 0, state[3] as i32);

            for poly_word in polys {
                let mut m = _mm256_loadu_si256(poly_word.as_ptr().cast::<__m256i>());
                for _ in 0..32 {
                    let mask = _mm256_srai_epi32::<31>(m);
                    a0 = _mm256_xor_si256(a0, _mm256_and_si256(v0, mask));
                    a1 = _mm256_xor_si256(a1, _mm256_and_si256(v1, mask));
                    a2 = _mm256_xor_si256(a2, _mm256_and_si256(v2, mask));
                    a3 = _mm256_xor_si256(a3, _mm256_and_si256(v3, mask));
                    m = _mm256_add_epi32(m, m);
                    step_state(&mut v0, &mut v1, &mut v2, &mut v3);
                }
            }

            (a0, a1, a2, a3)
        }
    }

    #[target_feature(enable = "avx2")]
    unsafe fn fill_8lane_block(
        state: &mut [u32; 4],
        dst: &mut [u8],
        block_steps: usize,
        polys: &[[u32; 8]; 4],
    ) {
        let stride = block_steps * 4;
        debug_assert_eq!(block_steps % 4, 0);
        debug_assert_eq!(dst.len(), 8 * stride);

        // SAFETY: Caller ensures AVX2 is available, `block_steps % 4 == 0`, and
        // `dst.len() == 8 * block_steps * 4`. Each iteration writes 16 bytes at
        // `lane * stride + off` for `lane` in `0..8`, all strictly within `dst`
        // and pairwise disjoint.
        unsafe {
            let (mut s0, mut s1, mut s2, mut s3) = jump7_lanes(*state, polys);
            let base = dst.as_mut_ptr();
            let mut off = 0usize;

            while off < stride {
                let r0 = step_u32x8(&mut s0, &mut s1, &mut s2, &mut s3);
                let r1 = step_u32x8(&mut s0, &mut s1, &mut s2, &mut s3);
                let r2 = step_u32x8(&mut s0, &mut s1, &mut s2, &mut s3);
                let r3 = step_u32x8(&mut s0, &mut s1, &mut s2, &mut s3);

                // In-lane 4x4 transpose of u32 lanes for contiguous 16-byte stores.
                let u0 = _mm256_unpacklo_epi32(r0, r1);
                let u1 = _mm256_unpackhi_epi32(r0, r1);
                let u2 = _mm256_unpacklo_epi32(r2, r3);
                let u3 = _mm256_unpackhi_epi32(r2, r3);

                let o04 = _mm256_unpacklo_epi64(u0, u2);
                let o15 = _mm256_unpackhi_epi64(u0, u2);
                let o26 = _mm256_unpacklo_epi64(u1, u3);
                let o37 = _mm256_unpackhi_epi64(u1, u3);

                _mm_storeu_si128(base.add(off).cast::<__m128i>(), _mm256_castsi256_si128(o04));
                _mm_storeu_si128(
                    base.add(stride + off).cast::<__m128i>(),
                    _mm256_castsi256_si128(o15),
                );
                _mm_storeu_si128(
                    base.add(2 * stride + off).cast::<__m128i>(),
                    _mm256_castsi256_si128(o26),
                );
                _mm_storeu_si128(
                    base.add(3 * stride + off).cast::<__m128i>(),
                    _mm256_castsi256_si128(o37),
                );
                _mm_storeu_si128(
                    base.add(4 * stride + off).cast::<__m128i>(),
                    _mm256_extracti128_si256::<1>(o04),
                );
                _mm_storeu_si128(
                    base.add(5 * stride + off).cast::<__m128i>(),
                    _mm256_extracti128_si256::<1>(o15),
                );
                _mm_storeu_si128(
                    base.add(6 * stride + off).cast::<__m128i>(),
                    _mm256_extracti128_si256::<1>(o26),
                );
                _mm_storeu_si128(
                    base.add(7 * stride + off).cast::<__m128i>(),
                    _mm256_extracti128_si256::<1>(o37),
                );

                off += 16;
            }

            // Lane 7 started at +7*B steps and advanced B steps, ending at +8*B.
            state[0] = _mm256_extract_epi32::<7>(s0) as u32;
            state[1] = _mm256_extract_epi32::<7>(s1) as u32;
            state[2] = _mm256_extract_epi32::<7>(s2) as u32;
            state[3] = _mm256_extract_epi32::<7>(s3) as u32;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Xoshiro128PlusPlus;
    use rand_core::{Rng, SeedableRng};

    #[test]
    fn reference() {
        let mut rng =
            Xoshiro128PlusPlus::from_seed([1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0]);
        // These values were produced with the reference implementation:
        // https://xoshiro.di.unimi.it/xoshiro128plusplus.c
        let expected = [
            641, 1573767, 3222811527, 3517856514, 836907274, 4247214768, 3867114732, 1355841295,
            495546011, 621204420,
        ];
        for &e in &expected {
            assert_eq!(rng.next_u32(), e);
        }
    }

    #[test]
    fn stable_seed_from_u64_and_from_seed() {
        // We don't guarantee value-stability for SmallRng but this
        // could influence keeping stability whenever possible (e.g. after optimizations).
        let mut rng = Xoshiro128PlusPlus::seed_from_u64(0);
        // from_seed([0; 16]) should produce the same state as seed_from_u64(0).
        let mut rng_from_seed_0 = Xoshiro128PlusPlus::from_seed([0; 16]);
        let expected = [
            1179900579, 1938959192, 3089844957, 3657088315, 1015453891, 479942911, 3433842246,
            669252886, 3985671746, 2737205563,
        ];
        for &e in &expected {
            assert_eq!(rng.next_u32(), e);
            assert_eq!(rng_from_seed_0.next_u32(), e);
        }
    }

    #[test]
    fn fill_bytes_matches_next_u32() {
        const LENGTHS: &[usize] = &[
            0, 1, 3, 4, 7, 1024, 4_095, 4_096, 4_097, 8_191, 8_192, 8_193, 12_288, 16_383, 16_384,
            16_385, 28_672, 32_768, 32_771,
        ];
        let seeds = [
            Xoshiro128PlusPlus::seed_from_u64(0),
            Xoshiro128PlusPlus::seed_from_u64(0x9e37_79b9_7f4a_7c15),
            Xoshiro128PlusPlus::from_seed([1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0]),
        ];

        let mut actual = [0u8; 32_771];
        let mut expected = [0u8; 32_771];

        for base_rng in &seeds {
            for &len in LENGTHS {
                let mut rng_fill = base_rng.clone();
                let mut rng_ref = base_rng.clone();

                let dst = &mut actual[..len];
                dst.fill(0xAA);
                rng_fill.fill_bytes(dst);

                let exp = &mut expected[..len];
                let mut chunks = exp.chunks_exact_mut(4);
                for chunk in &mut chunks {
                    chunk.copy_from_slice(&rng_ref.next_u32().to_le_bytes());
                }
                let rem = chunks.into_remainder();
                if !rem.is_empty() {
                    let word = rng_ref.next_u32().to_le_bytes();
                    rem.copy_from_slice(&word[..rem.len()]);
                }

                assert_eq!(dst, exp, "byte mismatch at len={len}");
                assert_eq!(rng_fill, rng_ref, "final state mismatch at len={len}");
                assert_eq!(
                    rng_fill.next_u32(),
                    rng_ref.next_u32(),
                    "post-fill next_u32 mismatch at len={len}"
                );
            }
        }
    }
}
