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

/// A xoshiro256++ random number generator.
///
/// The xoshiro256++ algorithm is not suitable for cryptographic purposes, but
/// is very fast and has excellent statistical properties.
///
/// The algorithm used here is translated from [the `xoshiro256plusplus.c`
/// reference source code](https://xoshiro.di.unimi.it/xoshiro256plusplus.c) by
/// David Blackman and Sebastiano Vigna.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
pub struct Xoshiro256PlusPlus {
    s: [u64; 4],
}

impl SeedableRng for Xoshiro256PlusPlus {
    type Seed = [u8; 32];

    /// Create a new `Xoshiro256PlusPlus`.  If `seed` is entirely 0, it will be
    /// mapped to a different seed.
    #[inline]
    fn from_seed(seed: [u8; 32]) -> Xoshiro256PlusPlus {
        let state = utils::read_words(&seed);
        // Check for zero on aligned integers for better code generation.
        // Furthermore, seed_from_u64(0) will expand to a constant when optimized.
        if state.iter().all(|&x| x == 0) {
            return Self::seed_from_u64(0);
        }
        Xoshiro256PlusPlus { s: state }
    }

    /// Create a new `Xoshiro256PlusPlus` from a `u64` seed.
    ///
    /// This uses the SplitMix64 generator internally.
    #[inline]
    fn seed_from_u64(mut state: u64) -> Self {
        const PHI: u64 = 0x9e3779b97f4a7c15;
        let mut s = [0; 4];
        for i in s.iter_mut() {
            state = state.wrapping_add(PHI);
            let mut z = state;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
            z = z ^ (z >> 31);
            *i = z;
        }
        // By using a non-zero PHI we are guaranteed to generate a non-zero state
        // Thus preventing a recursion between from_seed and seed_from_u64.
        debug_assert_ne!(s, [0; 4]);
        Xoshiro256PlusPlus { s }
    }
}

impl TryRng for Xoshiro256PlusPlus {
    type Error = Infallible;

    #[inline]
    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        // The lowest bits have some linear dependencies, so we use the
        // upper bits instead.
        self.try_next_u64().map(|val| (val >> 32) as u32)
    }

    #[inline]
    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        let res = self.s[0]
            .wrapping_add(self.s[3])
            .rotate_left(23)
            .wrapping_add(self.s[0]);

        let t = self.s[1] << 17;

        self.s[2] ^= self.s[0];
        self.s[3] ^= self.s[1];
        self.s[1] ^= self.s[2];
        self.s[0] ^= self.s[3];

        self.s[2] ^= t;

        self.s[3] = self.s[3].rotate_left(45);

        Ok(res)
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
        utils::fill_bytes_via_next_word(dst, || self.try_next_u64())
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
        __m256i, _mm256_add_epi64, _mm256_and_si256, _mm256_cmpgt_epi64, _mm256_extract_epi64,
        _mm256_loadu_si256, _mm256_or_si256, _mm256_permute2x128_si256, _mm256_set_epi64x,
        _mm256_set1_epi64x, _mm256_setzero_si256, _mm256_slli_epi64, _mm256_srli_epi64,
        _mm256_storeu_si256, _mm256_unpackhi_epi64, _mm256_unpacklo_epi64, _mm256_xor_si256,
    };

    const BLOCK_STEPS: usize = 512;
    const BLOCK_BYTES: usize = 4 * BLOCK_STEPS * 8;
    pub(super) const MIN_BYTES: usize = BLOCK_BYTES;

    // Bit-reversed GF(2) jump polynomials x^(k*512) mod P(x) for xoshiro256++'s linear
    // transition matrix (characteristic polynomial P(x) of degree 256 over GF(2)).
    // Each row w in 0..4 packs [0, rev(poly_512[w]), rev(poly_1024[w]), rev(poly_1536[w])]
    // so MSB-first shifts via `vpaddq` + `vpcmpgtq` advance 3 independent lanes from
    // the current state in parallel without GPR-to-XMM transfers.
    const JUMP_512: [[u64; 4]; 4] = [
        [
            0,
            0x912d2c70c8be4ce3,
            0x140ff27ddd608060,
            0x2891a39ed4d848f4,
        ],
        [
            0,
            0x21bef725e7ae6f81,
            0xc95bbb2a16eb87d8,
            0x918d59179f05853b,
        ],
        [
            0,
            0x5b93aa06a6d92bb6,
            0x219b0c46d75f6a21,
            0xfcbb659e0e77cbb0,
        ],
        [
            0,
            0xac20c974ec6e9e7d,
            0x470fc2f39c2e0aa6,
            0xf983662861e2f55d,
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
        rng: &mut super::Xoshiro256PlusPlus,
        mut dst: &mut [u8],
    ) -> Result<(), super::Infallible> {
        if has_avx2() {
            // SAFETY: `has_avx2()` guarantees AVX2 support on the executing x86_64 CPU.
            unsafe {
                while dst.len() >= BLOCK_BYTES {
                    let (chunk, rest) = dst.split_at_mut(BLOCK_BYTES);
                    fill_4lane_block(&mut rng.s, chunk);
                    dst = rest;
                }
            }
        }
        super::utils::fill_bytes_via_next_word(dst, || super::TryRng::try_next_u64(rng))
    }

    #[inline]
    #[target_feature(enable = "avx2")]
    unsafe fn step_state(s0: &mut __m256i, s1: &mut __m256i, s2: &mut __m256i, s3: &mut __m256i) {
        // SAFETY: Caller ensures AVX2 is available via `#[target_feature(enable = "avx2")]`.
        unsafe {
            let t = _mm256_slli_epi64::<17>(*s1);
            *s2 = _mm256_xor_si256(*s2, *s0);
            *s3 = _mm256_xor_si256(*s3, *s1);
            *s1 = _mm256_xor_si256(*s1, *s2);
            *s0 = _mm256_xor_si256(*s0, *s3);
            *s2 = _mm256_xor_si256(*s2, t);
            *s3 = _mm256_or_si256(_mm256_slli_epi64::<45>(*s3), _mm256_srli_epi64::<19>(*s3));
        }
    }

    #[inline]
    #[target_feature(enable = "avx2")]
    unsafe fn step_u64x4(
        s0: &mut __m256i,
        s1: &mut __m256i,
        s2: &mut __m256i,
        s3: &mut __m256i,
    ) -> __m256i {
        // SAFETY: Caller ensures AVX2 is available via `#[target_feature(enable = "avx2")]`.
        unsafe {
            let sum = _mm256_add_epi64(*s0, *s3);
            let rot = _mm256_or_si256(_mm256_slli_epi64::<23>(sum), _mm256_srli_epi64::<41>(sum));
            let res = _mm256_add_epi64(rot, *s0);
            step_state(s0, s1, s2, s3);
            res
        }
    }

    #[inline]
    #[target_feature(enable = "avx2")]
    unsafe fn jump3_lanes(
        state: [u64; 4],
        polys: &[[u64; 4]; 4],
    ) -> (__m256i, __m256i, __m256i, __m256i) {
        // SAFETY: Caller ensures AVX2 is available; `polys[w]` has 4 `u64`s (32 bytes).
        unsafe {
            let zero = _mm256_setzero_si256();
            let mut v0 = _mm256_set1_epi64x(state[0] as i64);
            let mut v1 = _mm256_set1_epi64x(state[1] as i64);
            let mut v2 = _mm256_set1_epi64x(state[2] as i64);
            let mut v3 = _mm256_set1_epi64x(state[3] as i64);

            // Lane 0 keeps the unjumped state; lanes 1..3 accumulate jump polynomials.
            let mut a0 = _mm256_set_epi64x(0, 0, 0, state[0] as i64);
            let mut a1 = _mm256_set_epi64x(0, 0, 0, state[1] as i64);
            let mut a2 = _mm256_set_epi64x(0, 0, 0, state[2] as i64);
            let mut a3 = _mm256_set_epi64x(0, 0, 0, state[3] as i64);

            for poly_word in polys {
                let mut m = _mm256_loadu_si256(poly_word.as_ptr().cast::<__m256i>());
                for _ in 0..64 {
                    let mask = _mm256_cmpgt_epi64(zero, m);
                    a0 = _mm256_xor_si256(a0, _mm256_and_si256(v0, mask));
                    a1 = _mm256_xor_si256(a1, _mm256_and_si256(v1, mask));
                    a2 = _mm256_xor_si256(a2, _mm256_and_si256(v2, mask));
                    a3 = _mm256_xor_si256(a3, _mm256_and_si256(v3, mask));
                    m = _mm256_add_epi64(m, m);
                    step_state(&mut v0, &mut v1, &mut v2, &mut v3);
                }
            }

            (a0, a1, a2, a3)
        }
    }

    #[target_feature(enable = "avx2")]
    unsafe fn fill_4lane_block(state: &mut [u64; 4], dst: &mut [u8]) {
        const STRIDE: usize = BLOCK_STEPS * 8;
        const { assert!(BLOCK_STEPS % 4 == 0) };
        debug_assert_eq!(dst.len(), 4 * STRIDE);

        // SAFETY: Caller ensures AVX2 is available and `dst.len() == 4 * BLOCK_STEPS * 8`.
        // Each iteration writes 32 bytes at `lane * STRIDE + off` for `lane` in `0..4`,
        // all strictly within `dst` and pairwise disjoint.
        unsafe {
            let (mut s0, mut s1, mut s2, mut s3) = jump3_lanes(*state, &JUMP_512);
            let base = dst.as_mut_ptr();
            let mut off = 0usize;

            while off < STRIDE {
                let r0 = step_u64x4(&mut s0, &mut s1, &mut s2, &mut s3);
                let r1 = step_u64x4(&mut s0, &mut s1, &mut s2, &mut s3);
                let r2 = step_u64x4(&mut s0, &mut s1, &mut s2, &mut s3);
                let r3 = step_u64x4(&mut s0, &mut s1, &mut s2, &mut s3);

                // 4x4 transpose of u64 lanes for contiguous 32-byte little-endian stores.
                let t0 = _mm256_unpacklo_epi64(r0, r1);
                let t1 = _mm256_unpackhi_epi64(r0, r1);
                let t2 = _mm256_unpacklo_epi64(r2, r3);
                let t3 = _mm256_unpackhi_epi64(r2, r3);

                let lane0 = _mm256_permute2x128_si256::<0x20>(t0, t2);
                let lane1 = _mm256_permute2x128_si256::<0x20>(t1, t3);
                let lane2 = _mm256_permute2x128_si256::<0x31>(t0, t2);
                let lane3 = _mm256_permute2x128_si256::<0x31>(t1, t3);

                _mm256_storeu_si256(base.add(off).cast::<__m256i>(), lane0);
                _mm256_storeu_si256(base.add(STRIDE + off).cast::<__m256i>(), lane1);
                _mm256_storeu_si256(base.add(2 * STRIDE + off).cast::<__m256i>(), lane2);
                _mm256_storeu_si256(base.add(3 * STRIDE + off).cast::<__m256i>(), lane3);

                off += 32;
            }

            // Lane 3 started at +3*BLOCK_STEPS and advanced BLOCK_STEPS, ending at +4*BLOCK_STEPS.
            state[0] = _mm256_extract_epi64::<3>(s0) as u64;
            state[1] = _mm256_extract_epi64::<3>(s1) as u64;
            state[2] = _mm256_extract_epi64::<3>(s2) as u64;
            state[3] = _mm256_extract_epi64::<3>(s3) as u64;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Xoshiro256PlusPlus;
    use rand_core::{Rng, SeedableRng};

    #[test]
    fn reference() {
        let mut rng = Xoshiro256PlusPlus::from_seed([
            1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0,
            0, 0, 0,
        ]);
        // These values were produced with the reference implementation:
        // https://xoshiro.di.unimi.it/xoshiro256plusplus.c
        let expected = [
            41943041,
            58720359,
            3588806011781223,
            3591011842654386,
            9228616714210784205,
            9973669472204895162,
            14011001112246962877,
            12406186145184390807,
            15849039046786891736,
            10450023813501588000,
        ];
        for &e in &expected {
            assert_eq!(rng.next_u64(), e);
        }
    }

    #[test]
    fn stable_seed_from_u64_and_from_seed() {
        // We don't guarantee value-stability for SmallRng but this
        // could influence keeping stability whenever possible (e.g. after optimizations).
        let mut rng = Xoshiro256PlusPlus::seed_from_u64(0);
        // from_seed([0; 32]) should produce the same state as seed_from_u64(0).
        let mut rng_from_seed_0 = Xoshiro256PlusPlus::from_seed([0; 32]);
        let expected = [
            5987356902031041503,
            7051070477665621255,
            6633766593972829180,
            211316841551650330,
            9136120204379184874,
            379361710973160858,
            15813423377499357806,
            15596884590815070553,
            5439680534584881407,
            1369371744833522710,
        ];
        for &e in &expected {
            assert_eq!(rng.next_u64(), e);
            assert_eq!(rng_from_seed_0.next_u64(), e);
        }
    }

    #[test]
    fn fill_bytes_matches_next_u64() {
        const LENGTHS: &[usize] = &[
            0, 1, 7, 8, 15, 1024, 16_383, 16_384, 16_385, 32_767, 32_768, 32_769, 49_152, 65_536,
            65_555,
        ];
        let seeds = [
            Xoshiro256PlusPlus::seed_from_u64(0),
            Xoshiro256PlusPlus::seed_from_u64(0x9e37_79b9_7f4a_7c15),
            Xoshiro256PlusPlus::from_seed([
                1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0,
                0, 0, 0, 0,
            ]),
        ];

        let mut actual = [0u8; 65_555];
        let mut expected = [0u8; 65_555];

        for base_rng in &seeds {
            for &len in LENGTHS {
                let mut rng_fill = base_rng.clone();
                let mut rng_ref = base_rng.clone();

                let dst = &mut actual[..len];
                dst.fill(0xAA);
                rng_fill.fill_bytes(dst);

                let exp = &mut expected[..len];
                let mut chunks = exp.chunks_exact_mut(8);
                for chunk in &mut chunks {
                    chunk.copy_from_slice(&rng_ref.next_u64().to_le_bytes());
                }
                let rem = chunks.into_remainder();
                if !rem.is_empty() {
                    let word = rng_ref.next_u64().to_le_bytes();
                    rem.copy_from_slice(&word[..rem.len()]);
                }

                assert_eq!(dst, exp, "byte mismatch at len={len}");
                assert_eq!(rng_fill, rng_ref, "final state mismatch at len={len}");
                assert_eq!(
                    rng_fill.next_u64(),
                    rng_ref.next_u64(),
                    "post-fill next_u64 mismatch at len={len}"
                );
            }
        }
    }
}
