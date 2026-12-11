//! Keccak-f[1600] (FIPS 202 section 3.4) on one state or on lane_count independent states at
//! once, and the SHAKE256 sponge (FIPS 202 section 6.2) on one state.
//!
//! Multi(lane_count) holds lane x + 5y of every state in one vector, so each step of a round
//! is one vector operation for all states: AVX-512 runs 8 states (vprolq for rho, vpternlogq
//! for the parities of theta and for chi), AVX2 4, SSE2 2. On AArch64 Multi(4) is NeonScalar:
//! two states in NEON vectors and two in general registers, in one loop. The scalar permutation
//! uses the plain round where BMI1 gives a fused and-not and AVX-512 is absent (870 against
//! 942 cycles on Zen 5 built for x86_64_v3); elsewhere the lane-complementing transform of the
//! Keccak team's implementation notes, which trades the 25 NOTs of chi for 6 complements per
//! row pattern and, with AVX-512, keeps the compiler from vectorizing the round across lanes
//! (the plain round measured 2.1x slower there). On Apple cores with FEAT_SHA3 every
//! Multi width runs its states two at a time in NEON vectors (Sha3Pair).
//!
//! Callers that know some lanes are zero before the permutation, or need only the first few
//! lanes after it, call permuteInline so the first and last rounds fold to what is used.

const std = @import("std");
const builtin = @import("builtin");
const assert = std.debug.assert;

pub const backend = @import("keccak/backend.zig");
pub const rows = @import("keccak/rows.zig");

pub const state_lanes = 25;
pub const row_lanes = 5;
pub const lane_bytes = 8;
pub const lane_bits = 64;
pub const state_bytes = state_lanes * lane_bytes;
pub const rounds = 24;
/// SHAKE256: capacity 512 bits, so 136 bytes (17 lanes) of rate.
pub const shake256_rate_bytes = 136;
pub const shake256_rate_lanes = shake256_rate_bytes / lane_bytes;
/// SHAKE domain bits 1111 then the first pad10*1 bit (FIPS 202 section 6.2 and B.2).
pub const shake_domain_byte: u8 = 0x1f;
/// The last pad10*1 bit, in the last byte of the rate.
pub const pad_last_byte: u8 = 0x80;
pub const pad_last_lane: u64 = @as(u64, pad_last_byte) << (lane_bits - 8);

pub const State = [state_lanes]u64;

/// RC[i] of the 24 rounds of Keccak-p[1600, 24] (FIPS 202 algorithm 5 and 6).
pub const round_constants = [rounds]u64{
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
};

/// rho offsets of lane x + 5y (FIPS 202 table 2).
pub const rotations = [state_lanes]u6{
    0,  1,  62, 28, 27,
    36, 44, 6,  55, 20,
    3,  10, 43, 25, 39,
    41, 45, 15, 21, 8,
    18, 2,  61, 56, 14,
};

/// pi moves lane x + 5y to lane y + 5((2x + 3y) mod 5).
pub fn piTarget(comptime index: usize) usize {
    const x = index % row_lanes;
    const y = index / row_lanes;
    return y + row_lanes * ((2 * x + 3 * y) % row_lanes);
}

/// Comptime unrolling budget of the inlined rounds at one call site.
const unroll_branch_quota = 20_000;

/// Lanes complemented in the lane-complementing representation (lanes 1, 2, 8, 12, 17, 20).
const complemented_lanes = [_]usize{ 1, 2, 8, 12, 17, 20 };

/// The rounds of Keccak-f[1600] on Word, a u64 or a vector of u64 (one state per element).
pub fn Rounds(comptime Word: type) type {
    return struct {
        pub inline fn splat(value: u64) Word {
            return if (@typeInfo(Word) == .vector) @splat(value) else value;
        }

        pub inline fn rotate(word: Word, comptime amount: u6) Word {
            if (amount == 0) return word;
            return std.math.rotl(Word, word, @as(u7, amount));
        }

        /// One round (theta, rho, pi, chi, iota) on lanes.
        pub inline fn round(lanes: *[state_lanes]Word, round_constant: u64) void {
            @setEvalBranchQuota(unroll_branch_quota);
            var parity: [row_lanes]Word = undefined;
            inline for (0..row_lanes) |x| {
                parity[x] = lanes[x] ^ lanes[x + 5] ^ lanes[x + 10] ^ lanes[x + 15] ^ lanes[x + 20];
            }
            var moved: [state_lanes]Word = undefined;
            inline for (0..row_lanes) |x| {
                const column_effect = parity[(x + 4) % row_lanes] ^ rotate(parity[(x + 1) % row_lanes], 1);
                inline for (0..row_lanes) |y| {
                    const index = x + row_lanes * y;
                    moved[comptime piTarget(index)] = rotate(lanes[index] ^ column_effect, rotations[index]);
                }
            }
            inline for (0..row_lanes) |y| {
                const row = row_lanes * y;
                inline for (0..row_lanes) |x| {
                    lanes[row + x] = moved[row + x] ^ (~moved[row + (x + 1) % row_lanes] & moved[row + (x + 2) % row_lanes]);
                }
            }
            lanes[0] ^= splat(round_constant);
        }

        /// Final round computing only the first out_words lanes of row 0.
        pub inline fn roundFinalRow0(comptime out_words: usize, lanes: *[state_lanes]Word, round_constant: u64) void {
            comptime assert(out_words >= 1);
            comptime assert(out_words <= row_lanes);
            @setEvalBranchQuota(unroll_branch_quota);
            var parity: [row_lanes]Word = undefined;
            inline for (0..row_lanes) |x| {
                parity[x] = lanes[x] ^ lanes[x + 5] ^ lanes[x + 10] ^ lanes[x + 15] ^ lanes[x + 20];
            }
            const needed_cols = if (out_words <= 2) out_words + 2 else row_lanes;
            var moved: [needed_cols]Word = undefined;
            inline for (0..needed_cols) |col| {
                const index = col * (row_lanes + 1);
                comptime assert(piTarget(index) == col);
                const column_effect = parity[(col + 4) % row_lanes] ^ rotate(parity[(col + 1) % row_lanes], 1);
                moved[col] = rotate(lanes[index] ^ column_effect, rotations[index]);
            }
            inline for (0..out_words) |x| {
                lanes[x] = moved[x] ^ (~moved[(x + 1) % row_lanes] & moved[(x + 2) % row_lanes]);
            }
            lanes[0] ^= splat(round_constant);
        }

        /// One round in the lane-complementing representation: the lanes of
        /// complemented_lanes hold their complements before and after.
        pub inline fn roundComplemented(lanes: *[state_lanes]Word, round_constant: u64) void {
            @setEvalBranchQuota(unroll_branch_quota);
            var parity: [row_lanes]Word = undefined;
            inline for (0..row_lanes) |x| {
                parity[x] = lanes[x] ^ lanes[x + 5] ^ lanes[x + 10] ^ lanes[x + 15] ^ lanes[x + 20];
            }
            var moved: [state_lanes]Word = undefined;
            inline for (0..row_lanes) |x| {
                const column_effect = parity[(x + 4) % row_lanes] ^ rotate(parity[(x + 1) % row_lanes], 1);
                inline for (0..row_lanes) |y| {
                    const index = x + row_lanes * y;
                    moved[comptime piTarget(index)] = rotate(lanes[index] ^ column_effect, rotations[index]);
                }
            }
            chiComplemented(lanes, &moved);
            lanes[0] ^= splat(round_constant);
        }

        /// chi with lanes 1, 2, 8, 12, 17 and 20 complemented on input and output (the
        /// "bebigokimisa" pattern): one NOT per row instead of five.
        inline fn chiComplemented(lanes: *[state_lanes]Word, b: *const [state_lanes]Word) void {
            lanes[0] = b[0] ^ (b[1] | b[2]);
            lanes[1] = b[1] ^ (~b[2] | b[3]);
            lanes[2] = b[2] ^ (b[3] & b[4]);
            lanes[3] = b[3] ^ (b[4] | b[0]);
            lanes[4] = b[4] ^ (b[0] & b[1]);
            lanes[5] = b[5] ^ (b[6] | b[7]);
            lanes[6] = b[6] ^ (b[7] & b[8]);
            lanes[7] = b[7] ^ (b[8] | ~b[9]);
            lanes[8] = b[8] ^ (b[9] | b[5]);
            lanes[9] = b[9] ^ (b[5] & b[6]);
            lanes[10] = b[10] ^ (b[11] | b[12]);
            lanes[11] = b[11] ^ (b[12] & b[13]);
            lanes[12] = b[12] ^ (~b[13] & b[14]);
            lanes[13] = ~b[13] ^ (b[14] | b[10]);
            lanes[14] = b[14] ^ (b[10] & b[11]);
            lanes[15] = b[15] ^ (b[16] & b[17]);
            lanes[16] = b[16] ^ (b[17] | b[18]);
            lanes[17] = b[17] ^ (~b[18] | b[19]);
            lanes[18] = ~b[18] ^ (b[19] & b[15]);
            lanes[19] = b[19] ^ (b[15] | b[16]);
            lanes[20] = b[20] ^ (~b[21] & b[22]);
            lanes[21] = ~b[21] ^ (b[22] | b[23]);
            lanes[22] = b[22] ^ (b[23] & b[24]);
            lanes[23] = b[23] ^ (b[24] | b[20]);
            lanes[24] = b[24] ^ (b[20] & b[21]);
        }

        /// Keccak-f[1600] inlined at the call site: the first round folds lanes the caller
        /// set to comptime zeros, and the last round drops lanes the caller never reads.
        /// The middle rounds go two per iteration, which measured 6% faster than one.
        pub inline fn permuteLanesInline(lanes: *[state_lanes]Word) void {
            @setEvalBranchQuota(unroll_branch_quota);
            comptime assert((rounds - 2) % 2 == 0);
            round(lanes, round_constants[0]);
            var index: usize = 1;
            while (index < rounds - 1) : (index += 2) {
                round(lanes, round_constants[index]);
                round(lanes, round_constants[index + 1]);
            }
            assert(index == rounds - 1);
            round(lanes, round_constants[rounds - 1]);
        }

        pub fn permuteLanes(lanes: *[state_lanes]Word) void {
            permuteLanesInline(lanes);
        }

        /// Keccak-f[1600] computing only lanes 0..out_words in the final round.
        pub fn permuteLanesRow0(comptime out_words: usize, lanes: *[state_lanes]Word) void {
            @setEvalBranchQuota(unroll_branch_quota);
            comptime assert((rounds - 2) % 2 == 0);
            round(lanes, round_constants[0]);
            var index: usize = 1;
            while (index < rounds - 1) : (index += 2) {
                round(lanes, round_constants[index]);
                round(lanes, round_constants[index + 1]);
            }
            assert(index == rounds - 1);
            roundFinalRow0(out_words, lanes, round_constants[rounds - 1]);
        }

        /// Inlined version so comptime-zero lanes in round 0 fold away on AVX-512/AVX2/SSE2.
        pub inline fn permuteLanesRow0Inline(comptime out_words: usize, lanes: *[state_lanes]Word) void {
            @setEvalBranchQuota(unroll_branch_quota);
            comptime assert((rounds - 2) % 2 == 0);
            round(lanes, round_constants[0]);
            var index: usize = 1;
            while (index < rounds - 1) : (index += 2) {
                round(lanes, round_constants[index]);
                round(lanes, round_constants[index + 1]);
            }
            assert(index == rounds - 1);
            roundFinalRow0(out_words, lanes, round_constants[rounds - 1]);
        }

        pub fn complement(lanes: *[state_lanes]Word) void {
            inline for (complemented_lanes) |index| lanes[index] = ~lanes[index];
        }

        /// Keccak-f[1600] through the lane-complementing representation.
        pub fn permuteLanesComplemented(lanes: *[state_lanes]Word) void {
            complement(lanes);
            for (round_constants) |round_constant| roundComplemented(lanes, round_constant);
            complement(lanes);
        }
    };
}

const Scalar = Rounds(u64);

/// Whether the scalar permutation runs the plain round: and-not without AVX-512 (or AArch64 BIC).
pub const scalar_plain = (builtin.cpu.arch == .x86_64 and
    builtin.cpu.has(.x86, .bmi) and
    !builtin.cpu.has(.x86, .avx512f)) or
    builtin.cpu.arch == .aarch64;

const has_neon = builtin.cpu.arch == .aarch64 and builtin.cpu.has(.aarch64, .neon);
const has_apple_sha3 = backend.apple_sha3;

/// Keccak-f[1600] on one state: as row vectors with AVX-512, else in general registers.
pub fn permute(state: *State) void {
    if (comptime has_apple_sha3) {
        Sha3Single.permute(state);
    } else if (rows.supported) {
        rows.permute(state);
    } else if (scalar_plain) {
        Scalar.permuteLanes(state);
    } else {
        Scalar.permuteLanesComplemented(state);
    }
}

/// Keccak-f[1600] on one state when only lanes 0..out_words are read afterwards.
pub fn permuteRow0(comptime out_words: usize, state: *State) void {
    comptime assert(out_words >= 1);
    comptime assert(out_words <= row_lanes);
    if (comptime has_apple_sha3) {
        Sha3Single.permuteRow0(out_words, state);
    } else if (rows.supported) {
        rows.permute(state);
    } else if (scalar_plain) {
        Scalar.permuteLanesRow0(out_words, state);
    } else {
        Scalar.permuteLanesComplemented(state);
    }
}

const permuteSingleState = permute;
const permuteSingleStateRow0 = permuteRow0;

/// Keccak-f[1600] on two states at once on Apple Silicon FEAT_SHA3, lane x + 5y of both in
/// one 128-bit NEON vector: each round is explicit EOR3, RAX1, XAR and BCAX instructions, so
/// the 25 vectors and one temporary stay in v0..v31 through all 24 rounds.
pub const Sha3Pair = struct {
    pub const Pair = @Vector(2, u64);
    pub const Lanes = [state_lanes]Pair;
    const PairRounds = Rounds(Pair);
    const sha3_asm = has_apple_sha3 and builtin.zig_backend == .stage2_llvm;
    const sha3_ext = ".arch_extension sha3\n";

    inline fn eor3(x: Pair, y: Pair, z: Pair) Pair {
        if (comptime sha3_asm) {
            return asm (sha3_ext ++ "eor3 %[out].16b, %[x].16b, %[y].16b, %[z].16b"
                : [out] "=w" (-> Pair),
                : [x] "w" (x),
                  [y] "w" (y),
                  [z] "w" (z),
            );
        }
        return x ^ y ^ z;
    }

    inline fn rax1(x: Pair, y: Pair) Pair {
        if (comptime sha3_asm) {
            return asm (sha3_ext ++ "rax1 %[out].2d, %[x].2d, %[y].2d"
                : [out] "=w" (-> Pair),
                : [x] "w" (x),
                  [y] "w" (y),
            );
        }
        return x ^ PairRounds.rotate(y, 1);
    }

    inline fn xar(x: Pair, y: Pair, comptime rotl: u6) Pair {
        if (comptime sha3_asm) {
            const rotr: u6 = @intCast((64 - @as(usize, rotl)) % 64);
            const digits = [2]u8{ '0' + (rotr / 10), '0' + (rotr % 10) };
            const imm: []const u8 = if (rotr >= 10) &digits else digits[1..2];
            return asm (sha3_ext ++ "xar %[out].2d, %[x].2d, %[y].2d, #" ++ imm
                : [out] "=w" (-> Pair),
                : [x] "w" (x),
                  [y] "w" (y),
            );
        }
        return PairRounds.rotate(x ^ y, rotl);
    }

    inline fn bcax(x: Pair, z: Pair, y: Pair) Pair {
        if (comptime sha3_asm) {
            return asm (sha3_ext ++ "bcax %[out].16b, %[x].16b, %[z].16b, %[y].16b"
                : [out] "=w" (-> Pair),
                : [x] "w" (x),
                  [z] "w" (z),
                  [y] "w" (y),
            );
        }
        return x ^ (~y & z);
    }

    /// One round in place: rho and pi walk the pi cycle from lane 1 with one temporary vector.
    inline fn round(a: *Lanes, round_constant: u64) void {
        @setEvalBranchQuota(unroll_branch_quota);
        var c: [row_lanes]Pair = undefined;
        inline for (0..row_lanes) |x| {
            c[x] = eor3(a[x], a[x + 5], eor3(a[x + 10], a[x + 15], a[x + 20]));
        }
        var d: [row_lanes]Pair = undefined;
        inline for (0..row_lanes) |x| {
            d[x] = rax1(c[(x + 4) % row_lanes], c[(x + 1) % row_lanes]);
        }
        const t = xar(a[1], d[1], 1);
        a[0] ^= d[0];
        a[1] = xar(a[6], d[1], 44);
        a[6] = xar(a[9], d[4], 20);
        a[9] = xar(a[22], d[2], 61);
        a[22] = xar(a[14], d[4], 39);
        a[14] = xar(a[20], d[0], 18);
        a[20] = xar(a[2], d[2], 62);
        a[2] = xar(a[12], d[2], 43);
        a[12] = xar(a[13], d[3], 25);
        a[13] = xar(a[19], d[4], 8);
        a[19] = xar(a[23], d[3], 56);
        a[23] = xar(a[15], d[0], 41);
        a[15] = xar(a[4], d[4], 27);
        a[4] = xar(a[24], d[4], 14);
        a[24] = xar(a[21], d[1], 2);
        a[21] = xar(a[8], d[3], 55);
        a[8] = xar(a[16], d[1], 45);
        a[16] = xar(a[5], d[0], 36);
        a[5] = xar(a[3], d[3], 28);
        a[3] = xar(a[18], d[3], 21);
        a[18] = xar(a[17], d[2], 15);
        a[17] = xar(a[11], d[1], 10);
        a[11] = xar(a[7], d[2], 6);
        a[7] = xar(a[10], d[0], 3);
        a[10] = t;
        const rc: Pair = @splat(round_constant);
        inline for (0..row_lanes) |y| {
            const row = row_lanes * y;
            const b0 = a[row];
            const b1 = a[row + 1];
            const b2 = a[row + 2];
            const b3 = a[row + 3];
            const b4 = a[row + 4];
            a[row] = bcax(b0, b2, b1);
            if (y == 0) a[0] ^= rc;
            a[row + 1] = bcax(b1, b3, b2);
            a[row + 2] = bcax(b2, b4, b3);
            a[row + 3] = bcax(b3, b0, b4);
            a[row + 4] = bcax(b4, b1, b0);
        }
    }

    /// The 24 rounds in a loop: fully unrolled they measured 82 to 84 ns per permutation and
    /// state on M1 Max against 78 here.
    pub fn permute(state: *Lanes) void {
        var a = state.*;
        for (round_constants) |round_constant| round(&a, round_constant);
        state.* = a;
    }

    /// Final round computing only lanes 0..out_words of row 0.
    inline fn roundFinalRow0(comptime out_words: usize, a: *Lanes, round_constant: u64) void {
        comptime assert(out_words >= 1);
        comptime assert(out_words <= row_lanes);
        @setEvalBranchQuota(unroll_branch_quota);
        var c: [row_lanes]Pair = undefined;
        inline for (0..row_lanes) |x| {
            c[x] = eor3(a[x], a[x + 5], eor3(a[x + 10], a[x + 15], a[x + 20]));
        }
        const needed_cols = if (out_words <= 2) out_words + 2 else row_lanes;
        var b: [needed_cols]Pair = undefined;
        inline for (0..needed_cols) |col| {
            const index = col * (row_lanes + 1);
            comptime assert(piTarget(index) == col);
            const d = rax1(c[(col + 4) % row_lanes], c[(col + 1) % row_lanes]);
            b[col] = if (index == 0) a[0] ^ d else xar(a[index], d, rotations[index]);
        }
        inline for (0..out_words) |x| {
            a[x] = bcax(b[x], b[(x + 2) % row_lanes], b[(x + 1) % row_lanes]);
        }
        a[0] ^= @as(Pair, @splat(round_constant));
    }

    fn isSparsePresent(comptime used_lanes: usize, comptime index: usize) bool {
        return index <= used_lanes or index == shake256_rate_lanes - 1;
    }

    inline fn sparseLaneValue(comptime used_lanes: usize, comptime index: usize, input: *const [used_lanes]Pair) Pair {
        if (index < used_lanes) return input[index];
        if (index == used_lanes and index == shake256_rate_lanes - 1) {
            return @as(Pair, @splat(shake_domain_byte ^ pad_last_lane));
        }
        if (index == used_lanes) return @as(Pair, @splat(shake_domain_byte));
        comptime assert(index == shake256_rate_lanes - 1);
        return @as(Pair, @splat(pad_last_lane));
    }

    /// Round 0 from a padded single-block SHAKE256 input of used_lanes vectors: skips zero lanes
    /// in theta parity and builds the 25-vector state directly in registers.
    inline fn round0Sparse(comptime used_lanes: usize, input: *const [used_lanes]Pair, a: *Lanes) void {
        comptime assert(used_lanes >= 1);
        comptime assert(used_lanes < shake256_rate_lanes);
        @setEvalBranchQuota(unroll_branch_quota);
        const zero: Pair = @splat(0);
        var c: [row_lanes]Pair = undefined;
        inline for (0..row_lanes) |x| {
            var present: [row_lanes]Pair = undefined;
            comptime var count: usize = 0;
            inline for (0..row_lanes) |y| {
                const idx = x + row_lanes * y;
                if (comptime isSparsePresent(used_lanes, idx)) {
                    present[count] = sparseLaneValue(used_lanes, idx, input);
                    count += 1;
                }
            }
            c[x] = switch (count) {
                0 => zero,
                1 => present[0],
                2 => present[0] ^ present[1],
                3 => eor3(present[0], present[1], present[2]),
                4 => eor3(present[0], present[1], present[2] ^ present[3]),
                5 => eor3(present[0], present[1], eor3(present[2], present[3], present[4])),
                else => unreachable,
            };
        }
        var d: [row_lanes]Pair = undefined;
        inline for (0..row_lanes) |x| {
            d[x] = rax1(c[(x + 4) % row_lanes], c[(x + 1) % row_lanes]);
        }
        var b: Lanes = undefined;
        inline for (0..state_lanes) |index| {
            const x = index % row_lanes;
            const target = comptime piTarget(index);
            if (index == 0) {
                b[target] = input[0] ^ d[0];
            } else if (comptime isSparsePresent(used_lanes, index)) {
                b[target] = xar(sparseLaneValue(used_lanes, index, input), d[x], rotations[index]);
            } else {
                b[target] = xar(zero, d[x], rotations[index]);
            }
        }
        inline for (0..row_lanes) |y| {
            const row = row_lanes * y;
            a[row] = bcax(b[row], b[row + 2], b[row + 1]);
            a[row + 1] = bcax(b[row + 1], b[row + 3], b[row + 2]);
            a[row + 2] = bcax(b[row + 2], b[row + 4], b[row + 3]);
            a[row + 3] = bcax(b[row + 3], b[row], b[row + 4]);
            a[row + 4] = bcax(b[row + 4], b[row + 1], b[row]);
        }
        a[0] ^= @as(Pair, @splat(round_constants[0]));
    }

    /// 23 full rounds plus row-0 final round.
    pub fn permuteRow0(comptime out_words: usize, state: *Lanes) void {
        var a = state.*;
        for (round_constants[0 .. rounds - 1]) |round_constant| round(&a, round_constant);
        roundFinalRow0(out_words, &a, round_constants[rounds - 1]);
        inline for (0..out_words) |index| state[index] = a[index];
    }

    /// Single-block SHAKE256 hash of two states directly from used_lanes inputs to out_words outputs.
    pub inline fn permuteSingleInline(comptime used_lanes: usize, comptime out_words: usize, input: *const [used_lanes]Pair) [out_words]Pair {
        var a: Lanes = undefined;
        round0Sparse(used_lanes, input, &a);
        for (round_constants[1 .. rounds - 1]) |round_constant| round(&a, round_constant);
        roundFinalRow0(out_words, &a, round_constants[rounds - 1]);
        return a[0..out_words].*;
    }

    pub fn permuteSingle(comptime used_lanes: usize, comptime out_words: usize, input: *const [used_lanes]Pair) [out_words]Pair {
        return permuteSingleInline(used_lanes, out_words, input);
    }
};

/// Keccak-f[1600] on three states at once on Apple Silicon FEAT_SHA3: two states in NEON
/// vectors (Sha3Pair, 25 of 32 vector registers) interleaved round-by-round with one scalar
/// state in general registers (25 of 29 GPRs), saturating both vector SHA3 and integer ALU
/// pipelines without spilling either register file.
pub const Sha3Triple = struct {
    inline fn round(pair: *Sha3Pair.Lanes, scalar: *State, round_constant: u64) void {
        @setEvalBranchQuota(unroll_branch_quota);
        var c: [row_lanes]Sha3Pair.Pair = undefined;
        inline for (0..row_lanes) |x| {
            c[x] = Sha3Pair.eor3(pair[x], pair[x + 5], Sha3Pair.eor3(pair[x + 10], pair[x + 15], pair[x + 20]));
        }
        var sc: [row_lanes]u64 = undefined;
        inline for (0..row_lanes) |x| {
            sc[x] = scalar[x] ^ scalar[x + 5] ^ scalar[x + 10] ^ scalar[x + 15] ^ scalar[x + 20];
        }
        var d: [row_lanes]Sha3Pair.Pair = undefined;
        inline for (0..row_lanes) |x| {
            d[x] = Sha3Pair.rax1(c[(x + 4) % row_lanes], c[(x + 1) % row_lanes]);
        }
        var sd: [row_lanes]u64 = undefined;
        inline for (0..row_lanes) |x| {
            sd[x] = sc[(x + 4) % row_lanes] ^ std.math.rotl(u64, sc[(x + 1) % row_lanes], 1);
        }

        const t = Sha3Pair.xar(pair[1], d[1], 1);
        pair[0] ^= d[0];
        pair[1] = Sha3Pair.xar(pair[6], d[1], 44);
        pair[6] = Sha3Pair.xar(pair[9], d[4], 20);
        pair[9] = Sha3Pair.xar(pair[22], d[2], 61);
        pair[22] = Sha3Pair.xar(pair[14], d[4], 39);
        pair[14] = Sha3Pair.xar(pair[20], d[0], 18);
        pair[20] = Sha3Pair.xar(pair[2], d[2], 62);
        pair[2] = Sha3Pair.xar(pair[12], d[2], 43);
        pair[12] = Sha3Pair.xar(pair[13], d[3], 25);
        pair[13] = Sha3Pair.xar(pair[19], d[4], 8);
        pair[19] = Sha3Pair.xar(pair[23], d[3], 56);
        pair[23] = Sha3Pair.xar(pair[15], d[0], 41);
        pair[15] = Sha3Pair.xar(pair[4], d[4], 27);
        pair[4] = Sha3Pair.xar(pair[24], d[4], 14);
        pair[24] = Sha3Pair.xar(pair[21], d[1], 2);
        pair[21] = Sha3Pair.xar(pair[8], d[3], 55);
        pair[8] = Sha3Pair.xar(pair[16], d[1], 45);
        pair[16] = Sha3Pair.xar(pair[5], d[0], 36);
        pair[5] = Sha3Pair.xar(pair[3], d[3], 28);
        pair[3] = Sha3Pair.xar(pair[18], d[3], 21);
        pair[18] = Sha3Pair.xar(pair[17], d[2], 15);
        pair[17] = Sha3Pair.xar(pair[11], d[1], 10);
        pair[11] = Sha3Pair.xar(pair[7], d[2], 6);
        pair[7] = Sha3Pair.xar(pair[10], d[0], 3);
        pair[10] = t;

        const st = std.math.rotl(u64, scalar[1] ^ sd[1], 1);
        scalar[0] ^= sd[0];
        scalar[1] = std.math.rotl(u64, scalar[6] ^ sd[1], 44);
        scalar[6] = std.math.rotl(u64, scalar[9] ^ sd[4], 20);
        scalar[9] = std.math.rotl(u64, scalar[22] ^ sd[2], 61);
        scalar[22] = std.math.rotl(u64, scalar[14] ^ sd[4], 39);
        scalar[14] = std.math.rotl(u64, scalar[20] ^ sd[0], 18);
        scalar[20] = std.math.rotl(u64, scalar[2] ^ sd[2], 62);
        scalar[2] = std.math.rotl(u64, scalar[12] ^ sd[2], 43);
        scalar[12] = std.math.rotl(u64, scalar[13] ^ sd[3], 25);
        scalar[13] = std.math.rotl(u64, scalar[19] ^ sd[4], 8);
        scalar[19] = std.math.rotl(u64, scalar[23] ^ sd[3], 56);
        scalar[23] = std.math.rotl(u64, scalar[15] ^ sd[0], 41);
        scalar[15] = std.math.rotl(u64, scalar[4] ^ sd[4], 27);
        scalar[4] = std.math.rotl(u64, scalar[24] ^ sd[4], 14);
        scalar[24] = std.math.rotl(u64, scalar[21] ^ sd[1], 2);
        scalar[21] = std.math.rotl(u64, scalar[8] ^ sd[3], 55);
        scalar[8] = std.math.rotl(u64, scalar[16] ^ sd[1], 45);
        scalar[16] = std.math.rotl(u64, scalar[5] ^ sd[0], 36);
        scalar[5] = std.math.rotl(u64, scalar[3] ^ sd[3], 28);
        scalar[3] = std.math.rotl(u64, scalar[18] ^ sd[3], 21);
        scalar[18] = std.math.rotl(u64, scalar[17] ^ sd[2], 15);
        scalar[17] = std.math.rotl(u64, scalar[11] ^ sd[1], 10);
        scalar[11] = std.math.rotl(u64, scalar[7] ^ sd[2], 6);
        scalar[7] = std.math.rotl(u64, scalar[10] ^ sd[0], 3);
        scalar[10] = st;

        const rc: Sha3Pair.Pair = @splat(round_constant);
        inline for (0..row_lanes) |y| {
            const row = row_lanes * y;
            const b0 = pair[row];
            const b1 = pair[row + 1];
            const b2 = pair[row + 2];
            const b3 = pair[row + 3];
            const b4 = pair[row + 4];
            pair[row] = Sha3Pair.bcax(b0, b2, b1);
            if (y == 0) pair[0] ^= rc;
            pair[row + 1] = Sha3Pair.bcax(b1, b3, b2);
            pair[row + 2] = Sha3Pair.bcax(b2, b4, b3);
            pair[row + 3] = Sha3Pair.bcax(b3, b0, b4);
            pair[row + 4] = Sha3Pair.bcax(b4, b1, b0);

            const sb0 = scalar[row];
            const sb1 = scalar[row + 1];
            const sb2 = scalar[row + 2];
            const sb3 = scalar[row + 3];
            const sb4 = scalar[row + 4];
            scalar[row] = sb0 ^ (~sb1 & sb2);
            if (y == 0) scalar[0] ^= round_constant;
            scalar[row + 1] = sb1 ^ (~sb2 & sb3);
            scalar[row + 2] = sb2 ^ (~sb3 & sb4);
            scalar[row + 3] = sb3 ^ (~sb4 & sb0);
            scalar[row + 4] = sb4 ^ (~sb0 & sb1);
        }
    }

    inline fn roundFinalRow0(comptime out_words: usize, pair: *Sha3Pair.Lanes, scalar: *State, round_constant: u64) void {
        Sha3Pair.roundFinalRow0(out_words, pair, round_constant);
        Scalar.roundFinalRow0(out_words, scalar, round_constant);
    }

    inline fn round0Sparse(
        comptime used_lanes: usize,
        pair_in: *const [used_lanes]Sha3Pair.Pair,
        scalar_in: *const [used_lanes]u64,
        pair: *Sha3Pair.Lanes,
        scalar: *State,
    ) void {
        Sha3Pair.round0Sparse(used_lanes, pair_in, pair);
        scalar.* = @splat(0);
        inline for (0..used_lanes) |idx| scalar[idx] = scalar_in[idx];
        scalar[used_lanes] ^= shake_domain_byte;
        scalar[shake256_rate_lanes - 1] ^= pad_last_lane;
        Scalar.round(scalar, round_constants[0]);
    }

    pub fn permute(pair: *Sha3Pair.Lanes, scalar: *State) void {
        var p = pair.*;
        var s = scalar.*;
        for (round_constants) |round_constant| round(&p, &s, round_constant);
        pair.* = p;
        scalar.* = s;
    }

    pub fn permuteRow0(comptime out_words: usize, pair: *Sha3Pair.Lanes, scalar: *State) void {
        var p = pair.*;
        var s = scalar.*;
        for (round_constants[0 .. rounds - 1]) |round_constant| round(&p, &s, round_constant);
        roundFinalRow0(out_words, &p, &s, round_constants[rounds - 1]);
        inline for (0..out_words) |index| {
            pair[index] = p[index];
            scalar[index] = s[index];
        }
    }

    pub fn SingleOut(comptime out_words: usize) type {
        return struct {
            pair: [out_words]Sha3Pair.Pair,
            scalar: [out_words]u64,
        };
    }

    pub inline fn permuteSingleInline(
        comptime used_lanes: usize,
        comptime out_words: usize,
        pair_in: *const [used_lanes]Sha3Pair.Pair,
        scalar_in: *const [used_lanes]u64,
    ) SingleOut(out_words) {
        var p: Sha3Pair.Lanes = undefined;
        var s: State = undefined;
        round0Sparse(used_lanes, pair_in, scalar_in, &p, &s);
        for (round_constants[1 .. rounds - 1]) |round_constant| round(&p, &s, round_constant);
        roundFinalRow0(out_words, &p, &s, round_constants[rounds - 1]);
        return .{
            .pair = p[0..out_words].*,
            .scalar = s[0..out_words].*,
        };
    }

    pub fn permuteSingle(
        comptime used_lanes: usize,
        comptime out_words: usize,
        pair_in: *const [used_lanes]Sha3Pair.Pair,
        scalar_in: *const [used_lanes]u64,
    ) SingleOut(out_words) {
        return permuteSingleInline(used_lanes, out_words, pair_in, scalar_in);
    }
};

/// Single-state Keccak-f[1600] on Apple Silicon FEAT_SHA3: each word duplicated into a
/// Sha3Pair vector, all 25 kept live across consecutive SHAKE256 rate blocks. Per permutation
/// on M1 Max, 159 to 165 ns against 188 to 196 for the same round in plain vector operations
/// and 210 for the scalar permutation.
pub const Sha3Single = struct {
    pub fn permute(state: *State) void {
        var lanes: Sha3Pair.Lanes = undefined;
        inline for (0..state_lanes) |index| lanes[index] = @splat(state[index]);
        Sha3Pair.permute(&lanes);
        inline for (0..state_lanes) |index| state[index] = lanes[index][0];
    }

    pub fn permuteRow0(comptime out_words: usize, state: *State) void {
        var lanes: Sha3Pair.Lanes = undefined;
        inline for (0..state_lanes) |index| lanes[index] = @splat(state[index]);
        Sha3Pair.permuteRow0(out_words, &lanes);
        inline for (0..out_words) |index| state[index] = lanes[index][0];
    }

    pub fn absorbBlocks(state: *State, blocks: []const u8) void {
        assert(blocks.len % shake256_rate_bytes == 0);
        var lanes: Sha3Pair.Lanes = undefined;
        inline for (0..state_lanes) |index| lanes[index] = @splat(state[index]);
        var offset: usize = 0;
        while (offset < blocks.len) : (offset += shake256_rate_bytes) {
            const block = blocks[offset..][0..shake256_rate_bytes];
            inline for (0..shake256_rate_lanes) |index| {
                const word = std.mem.readInt(u64, block[index * lane_bytes ..][0..lane_bytes], .little);
                lanes[index] ^= @as(Sha3Pair.Pair, @splat(word));
            }
            Sha3Pair.permute(&lanes);
        }
        inline for (0..state_lanes) |index| state[index] = lanes[index][0];
    }
};

/// Four states on AArch64: states 0 and 1 in one 128-bit NEON vector per lane, states 2 and 3
/// in general registers, each round of all three in one loop body so the vector and integer
/// pipelines run at once. A second vector pair would share the vector pipelines and a third
/// scalar state spills general registers. Per permutation and state on Neoverse V2: 248 ns
/// for two vector pairs, 276 for scalar, 174 for this split.
pub const NeonScalar = struct {
    pub const vector_states = 2;
    pub const scalar_states = 2;
    pub const lanes = vector_states + scalar_states;
    const Pair = @Vector(vector_states, u64);
    const Quad = @Vector(lanes, u64);
    const PairRounds = Rounds(Pair);

    /// Whether the vector round lets the compiler fuse theta's parities into EOR3, its rotate
    /// by one into RAX1 and chi into BCAX (FEAT_SHA3). Apple cores run those on every vector
    /// pipeline; Neoverse V2 runs them on one of four, where the unfused round, whose rotations
    /// still become XAR, signs SHAKE-128s in 630 ms against 778 fused.
    pub const fuse_default = builtin.os.tag == .macos or
        std.mem.startsWith(u8, builtin.cpu.model.name, "apple_");

    /// value, through an empty asm the compiler cannot see into: the operation that made it
    /// stays its own instruction instead of fusing into EOR3, BCAX or RAX1.
    inline fn unfused(value: Pair) Pair {
        return asm (""
            : [out] "=w" (-> Pair),
            : [in] "0" (value),
        );
    }

    /// Rounds(Pair).round with every partial parity, theta's rotate by one and chi's
    /// and-not kept as their own instructions.
    inline fn roundUnfused(lanes_of: *[state_lanes]Pair, round_constant: u64) void {
        @setEvalBranchQuota(unroll_branch_quota);
        var parity: [row_lanes]Pair = undefined;
        inline for (0..row_lanes) |x| {
            var sum = lanes_of[x];
            inline for (1..row_lanes) |y| sum = unfused(sum ^ lanes_of[x + row_lanes * y]);
            parity[x] = sum;
        }
        var moved: [state_lanes]Pair = undefined;
        inline for (0..row_lanes) |x| {
            const column_effect = parity[(x + 4) % row_lanes] ^ unfused(PairRounds.rotate(parity[(x + 1) % row_lanes], 1));
            inline for (0..row_lanes) |y| {
                const index = x + row_lanes * y;
                moved[comptime piTarget(index)] = PairRounds.rotate(unfused(lanes_of[index] ^ column_effect), rotations[index]);
            }
        }
        inline for (0..row_lanes) |y| {
            const row = row_lanes * y;
            inline for (0..row_lanes) |x| {
                lanes_of[row + x] = moved[row + x] ^ unfused(~moved[row + (x + 1) % row_lanes] & moved[row + (x + 2) % row_lanes]);
            }
        }
        lanes_of[0] ^= PairRounds.splat(round_constant);
    }

    inline fn round(comptime fuse: bool, pair: *[state_lanes]Pair, scalar: *[scalar_states]State, round_constant: u64) void {
        if (fuse) {
            PairRounds.round(pair, round_constant);
        } else {
            roundUnfused(pair, round_constant);
        }
        inline for (scalar) |*state| Scalar.round(state, round_constant);
    }

    inline fn roundUnfusedFinalRow0(comptime out_words: usize, lanes_of: *[state_lanes]Pair, round_constant: u64) void {
        comptime assert(out_words >= 1);
        comptime assert(out_words <= row_lanes);
        @setEvalBranchQuota(unroll_branch_quota);
        var parity: [row_lanes]Pair = undefined;
        inline for (0..row_lanes) |x| {
            var sum = lanes_of[x];
            inline for (1..row_lanes) |y| sum = unfused(sum ^ lanes_of[x + row_lanes * y]);
            parity[x] = sum;
        }
        const needed_cols = if (out_words <= 2) out_words + 2 else row_lanes;
        var moved: [needed_cols]Pair = undefined;
        inline for (0..needed_cols) |col| {
            const index = col * (row_lanes + 1);
            comptime assert(piTarget(index) == col);
            const column_effect = parity[(col + 4) % row_lanes] ^ unfused(PairRounds.rotate(parity[(col + 1) % row_lanes], 1));
            moved[col] = PairRounds.rotate(unfused(lanes_of[index] ^ column_effect), rotations[index]);
        }
        inline for (0..out_words) |x| {
            lanes_of[x] = moved[x] ^ unfused(~moved[(x + 1) % row_lanes] & moved[(x + 2) % row_lanes]);
        }
        lanes_of[0] ^= PairRounds.splat(round_constant);
    }

    inline fn roundFinalRow0(comptime fuse: bool, comptime out_words: usize, pair: *[state_lanes]Pair, scalar: *[scalar_states]State, round_constant: u64) void {
        if (fuse) {
            PairRounds.roundFinalRow0(out_words, pair, round_constant);
        } else {
            roundUnfusedFinalRow0(out_words, pair, round_constant);
        }
        inline for (scalar) |*state| Scalar.roundFinalRow0(out_words, state, round_constant);
    }

    /// Keccak-f[1600] on four states; the first and last rounds stay outside the loop so
    /// lanes the caller fixed or never reads fold, as in permuteLanesInline.
    pub inline fn permuteInline(comptime fuse: bool, states: *[state_lanes]Quad) void {
        @setEvalBranchQuota(unroll_branch_quota);
        var pair: [state_lanes]Pair = undefined;
        var scalar: [scalar_states]State = undefined;
        inline for (0..state_lanes) |index| {
            const word: [lanes]u64 = states[index];
            pair[index] = word[0..vector_states].*;
            inline for (0..scalar_states) |state| scalar[state][index] = word[vector_states + state];
        }
        round(fuse, &pair, &scalar, round_constants[0]);
        var index_round: usize = 1;
        while (index_round < rounds - 1) : (index_round += 2) {
            round(fuse, &pair, &scalar, round_constants[index_round]);
            round(fuse, &pair, &scalar, round_constants[index_round + 1]);
        }
        assert(index_round == rounds - 1);
        round(fuse, &pair, &scalar, round_constants[rounds - 1]);
        inline for (0..state_lanes) |index| {
            var word: [lanes]u64 = undefined;
            word[0..vector_states].* = pair[index];
            inline for (0..scalar_states) |state| word[vector_states + state] = scalar[state][index];
            states[index] = word;
        }
    }

    /// Keccak-f[1600] on four states computing only lanes 0..out_words in the final round.
    pub inline fn permuteRow0(comptime fuse: bool, comptime out_words: usize, states: *[state_lanes]Quad) void {
        @setEvalBranchQuota(unroll_branch_quota);
        var pair: [state_lanes]Pair = undefined;
        var scalar: [scalar_states]State = undefined;
        inline for (0..state_lanes) |index| {
            const word: [lanes]u64 = states[index];
            pair[index] = word[0..vector_states].*;
            inline for (0..scalar_states) |state| scalar[state][index] = word[vector_states + state];
        }
        round(fuse, &pair, &scalar, round_constants[0]);
        var index_round: usize = 1;
        while (index_round < rounds - 1) : (index_round += 2) {
            round(fuse, &pair, &scalar, round_constants[index_round]);
            round(fuse, &pair, &scalar, round_constants[index_round + 1]);
        }
        assert(index_round == rounds - 1);
        roundFinalRow0(fuse, out_words, &pair, &scalar, round_constants[rounds - 1]);
        inline for (0..out_words) |index| {
            var word: [lanes]u64 = undefined;
            word[0..vector_states].* = pair[index];
            inline for (0..scalar_states) |state| word[vector_states + state] = scalar[state][index];
            states[index] = word;
        }
    }
};

/// lane_count states, lane x + 5y of state i in element i of vector x + 5y.
pub fn Multi(comptime lane_count: usize) type {
    comptime assert(lane_count >= 2);
    comptime assert(std.math.isPowerOfTwo(lane_count));
    return struct {
        pub const lanes = lane_count;
        pub const Word = @Vector(lane_count, u64);
        pub const States = [state_lanes]Word;
        const R = Rounds(Word);
        pub const splat = R.splat;
        const split = has_neon and lane_count == NeonScalar.lanes;
        pub const pairs_sha3 = has_apple_sha3;

        pub fn permute(states: *States) void {
            if (pairs_sha3) {
                permutePairs(states);
            } else if (split) {
                NeonScalar.permuteInline(NeonScalar.fuse_default, states);
            } else {
                R.permuteLanes(states);
            }
        }

        pub inline fn permuteInline(states: *States) void {
            if (pairs_sha3) {
                permutePairs(states);
            } else if (split) {
                NeonScalar.permuteInline(NeonScalar.fuse_default, states);
            } else {
                R.permuteLanesInline(states);
            }
        }

        /// Permute only the active 0..valid states.
        pub fn permuteValid(states: *States, valid: usize) void {
            assert(valid >= 1);
            assert(valid <= lane_count);
            if (pairs_sha3) {
                permutePairsValid(states, valid);
                return;
            }
            if (valid == 1) {
                var lane0: State = undefined;
                inline for (0..state_lanes) |index| lane0[index] = states[index][0];
                permuteSingleState(&lane0);
                inline for (0..state_lanes) |index| states[index][0] = lane0[index];
                return;
            }
            @This().permute(states);
        }

        /// Permute when only lanes 0..out_words are read afterwards.
        pub fn permuteRow0(comptime out_words: usize, states: *States) void {
            permuteRow0Valid(out_words, states, lane_count);
        }

        /// Permute only the active 0..valid states when only lanes 0..out_words are read afterwards.
        pub fn permuteRow0Valid(comptime out_words: usize, states: *States, valid: usize) void {
            assert(valid >= 1);
            assert(valid <= lane_count);
            if (pairs_sha3) {
                permutePairsRow0Valid(out_words, states, valid);
                return;
            }
            if (valid == 1) {
                var lane0: State = undefined;
                inline for (0..state_lanes) |index| lane0[index] = states[index][0];
                permuteSingleStateRow0(out_words, &lane0);
                inline for (0..out_words) |index| states[index][0] = lane0[index];
                return;
            }
            if (split) {
                NeonScalar.permuteRow0(NeonScalar.fuse_default, out_words, states);
            } else {
                R.permuteLanesRow0(out_words, states);
            }
        }

        /// Inlined Row0 permutation so callers with comptime-zero lanes get round-0 folding on all arches.
        pub inline fn permuteRow0Inline(comptime out_words: usize, states: *States) void {
            if (pairs_sha3) {
                permutePairsRow0Valid(out_words, states, lane_count);
            } else if (split) {
                NeonScalar.permuteRow0(NeonScalar.fuse_default, out_words, states);
            } else {
                R.permuteLanesRow0Inline(out_words, states);
            }
        }

        /// Groups of three via Sha3Triple (one NEON FEAT_SHA3 pair + one scalar GPR state) when
        /// rem == 3 or rem >= 5, with Sha3Pair for the 1..4-state tail (e.g. 8 -> 3+3+2).
        fn permutePairs(states: *States) void {
            const words: *[state_lanes][lane_count]u64 = @ptrCast(states);
            comptime var first: usize = 0;
            inline while (first < lane_count) {
                const rem = lane_count - first;
                if (rem == 3 or rem >= 5) {
                    var pair: Sha3Pair.Lanes = undefined;
                    var scalar: State = undefined;
                    inline for (0..state_lanes) |index| {
                        pair[index] = words[index][first..][0..2].*;
                        scalar[index] = words[index][first + 2];
                    }
                    Sha3Triple.permute(&pair, &scalar);
                    inline for (0..state_lanes) |index| {
                        words[index][first..][0..2].* = pair[index];
                        words[index][first + 2] = scalar[index];
                    }
                    first += 3;
                } else {
                    var pair: Sha3Pair.Lanes = undefined;
                    inline for (0..state_lanes) |index| pair[index] = words[index][first..][0..2].*;
                    Sha3Pair.permute(&pair);
                    inline for (0..state_lanes) |index| words[index][first..][0..2].* = pair[index];
                    first += 2;
                }
            }
        }

        fn permutePairsValid(states: *States, valid: usize) void {
            const words: *[state_lanes][lane_count]u64 = @ptrCast(states);
            var first: usize = 0;
            while (first < valid) {
                const rem = valid - first;
                if (rem == 3 or rem >= 5) {
                    var pair: Sha3Pair.Lanes = undefined;
                    var scalar: State = undefined;
                    inline for (0..state_lanes) |index| {
                        pair[index] = words[index][first..][0..2].*;
                        scalar[index] = words[index][first + 2];
                    }
                    @call(.never_inline, Sha3Triple.permute, .{ &pair, &scalar });
                    inline for (0..state_lanes) |index| {
                        words[index][first..][0..2].* = pair[index];
                        words[index][first + 2] = scalar[index];
                    }
                    first += 3;
                } else {
                    var pair: Sha3Pair.Lanes = undefined;
                    inline for (0..state_lanes) |index| {
                        pair[index] = if (rem == 1)
                            .{ words[index][first], 0 }
                        else
                            words[index][first..][0..2].*;
                    }
                    @call(.never_inline, Sha3Pair.permute, .{&pair});
                    inline for (0..state_lanes) |index| {
                        if (rem == 1) {
                            words[index][first] = pair[index][0];
                        } else {
                            words[index][first..][0..2].* = pair[index];
                        }
                    }
                    first += 2;
                }
            }
        }

        fn permutePairsRow0Valid(comptime out_words: usize, states: *States, valid: usize) void {
            const words: *[state_lanes][lane_count]u64 = @ptrCast(states);
            var first: usize = 0;
            while (first < valid) {
                const rem = valid - first;
                if (rem == 3 or rem >= 5) {
                    var pair: Sha3Pair.Lanes = undefined;
                    var scalar: State = undefined;
                    inline for (0..state_lanes) |index| {
                        pair[index] = words[index][first..][0..2].*;
                        scalar[index] = words[index][first + 2];
                    }
                    @call(.never_inline, Sha3Triple.permuteRow0, .{ out_words, &pair, &scalar });
                    inline for (0..out_words) |index| {
                        words[index][first..][0..2].* = pair[index];
                        words[index][first + 2] = scalar[index];
                    }
                    first += 3;
                } else {
                    var pair: Sha3Pair.Lanes = undefined;
                    inline for (0..state_lanes) |index| {
                        pair[index] = if (rem == 1)
                            .{ words[index][first], 0 }
                        else
                            words[index][first..][0..2].*;
                    }
                    @call(.never_inline, Sha3Pair.permuteRow0, .{ out_words, &pair });
                    inline for (0..out_words) |index| {
                        if (rem == 1) {
                            words[index][first] = pair[index][0];
                        } else {
                            words[index][first..][0..2].* = pair[index];
                        }
                    }
                    first += 2;
                }
            }
        }

        /// The states with lane index of state lane set from states[lane].
        pub fn transpose(states: *const [lane_count]State) States {
            var out: States = undefined;
            inline for (0..state_lanes) |index| {
                var word: [lane_count]u64 = undefined;
                inline for (0..lane_count) |lane| word[lane] = states[lane][index];
                out[index] = word;
            }
            return out;
        }

        pub fn untranspose(states: *const States) [lane_count]State {
            var out: [lane_count]State = undefined;
            inline for (0..state_lanes) |index| {
                const word: [lane_count]u64 = states[index];
                inline for (0..lane_count) |lane| out[lane][index] = word[lane];
            }
            return out;
        }
    };
}

/// SHAKE256 (FIPS 202 section 6.2) on one state: absorb with update, then squeeze once.
pub const Shake256 = struct {
    state: State,
    /// Bytes of the current block absorbed so far.
    offset: usize,

    pub fn init() Shake256 {
        return .{ .state = @splat(0), .offset = 0 };
    }

    fn xorByte(self: *Shake256, position: usize, byte: u8) void {
        assert(position < shake256_rate_bytes);
        const shift: u6 = @intCast((position % lane_bytes) * 8);
        self.state[position / lane_bytes] ^= @as(u64, byte) << shift;
    }

    pub fn update(self: *Shake256, bytes: []const u8) void {
        assert(self.offset < shake256_rate_bytes);
        var rest = bytes;
        if (comptime has_apple_sha3) {
            if (self.offset == 0 and rest.len >= shake256_rate_bytes) {
                const whole = (rest.len / shake256_rate_bytes) * shake256_rate_bytes;
                Sha3Single.absorbBlocks(&self.state, rest[0..whole]);
                rest = rest[whole..];
            }
        }
        while (rest.len > 0) {
            if (rows.supported and self.offset == 0 and rest.len >= shake256_rate_bytes) {
                // Whole blocks stay in vector registers between permutations.
                const length = rest.len - rest.len % shake256_rate_bytes;
                rows.absorbBlocks(&self.state, rest[0..length]);
                rest = rest[length..];
                continue;
            }
            if (self.offset % lane_bytes == 0 and rest.len >= lane_bytes) {
                const lane_count = @min(rest.len, shake256_rate_bytes - self.offset) / lane_bytes;
                for (0..lane_count) |index| {
                    self.state[self.offset / lane_bytes + index] ^= std.mem.readInt(u64, rest[index * lane_bytes ..][0..lane_bytes], .little);
                }
                self.offset += lane_count * lane_bytes;
                rest = rest[lane_count * lane_bytes ..];
            } else {
                self.xorByte(self.offset, rest[0]);
                self.offset += 1;
                rest = rest[1..];
            }
            if (self.offset == shake256_rate_bytes) {
                permute(&self.state);
                self.offset = 0;
            }
        }
        assert(self.offset < shake256_rate_bytes);
    }

    /// Pads, then squeezes out.len bytes.
    pub fn final(self: *Shake256, out: []u8) void {
        assert(self.offset < shake256_rate_bytes);
        self.xorByte(self.offset, shake_domain_byte);
        self.xorByte(shake256_rate_bytes - 1, pad_last_byte);
        if (out.len <= 4 * lane_bytes) {
            permuteRow0(4, &self.state);
            squeezeBytes(&self.state, out);
            return;
        }
        var written: usize = 0;
        while (written < out.len) {
            permute(&self.state);
            const take = @min(out.len - written, shake256_rate_bytes);
            squeezeBytes(&self.state, out[written..][0..take]);
            written += take;
        }
        assert(written == out.len);
    }

    fn squeezeBytes(state: *const State, out: []u8) void {
        assert(out.len <= shake256_rate_bytes);
        for (out, 0..) |*byte, index| {
            const shift: u6 = @intCast((index % lane_bytes) * 8);
            byte.* = @truncate(state[index / lane_bytes] >> shift);
        }
    }
};

const testing = std.testing;
const StdKeccak = std.crypto.core.keccak.KeccakF(1600);

fn randomState(random: std.Random) State {
    var state: State = undefined;
    for (&state) |*lane| lane.* = random.int(u64);
    return state;
}

fn stdPermute(state: *const State) State {
    var reference: StdKeccak = .{ .st = state.* };
    reference.permute();
    return reference.st;
}

test "Keccak-f[1600] of the zero state is the FIPS 202 known answer" {
    var state: State = @splat(0);
    permute(&state);
    try testing.expectEqual(@as(u64, 0xf1258f7940e1dde7), state[0]);
    try testing.expectEqual(@as(u64, 0x84d5ccf933c0478a), state[1]);
    try testing.expectEqual(@as(u64, 0xeaf1ff7b5ceca249), state[24]);
    permute(&state);
    try testing.expectEqual(@as(u64, 0x2d5c954df96ecb3c), state[0]);
}

test "scalar, complemented and multi-state permutations equal std's Keccak-f[1600]" {
    var prng = std.Random.DefaultPrng.init(0x6b656363_616b0001);
    const random = prng.random();
    for (0..64) |_| {
        const input = randomState(random);
        const expected = stdPermute(&input);
        var plain = input;
        Scalar.permuteLanes(&plain);
        try testing.expectEqualSlices(u64, &expected, &plain);
        var complemented = input;
        Scalar.permuteLanesComplemented(&complemented);
        try testing.expectEqualSlices(u64, &expected, &complemented);
        var selected = input;
        permute(&selected);
        try testing.expectEqualSlices(u64, &expected, &selected);
    }
    inline for (.{ 2, 4, 8 }) |lane_count| {
        const M = Multi(lane_count);
        for (0..16) |_| {
            var inputs: [lane_count]State = undefined;
            for (&inputs) |*input| input.* = randomState(random);
            var states = M.transpose(&inputs);
            M.permute(&states);
            const outputs = M.untranspose(&states);
            for (&inputs, &outputs) |*input, *output| {
                try testing.expectEqualSlices(u64, &stdPermute(input), output);
            }
        }
    }
}

test "Sha3Single and Sha3Pair equal std's Keccak-f[1600]" {
    var prng = std.Random.DefaultPrng.init(0x6b656363_616b0004);
    const random = prng.random();
    for (0..16) |_| {
        const input = randomState(random);
        var actual = input;
        Sha3Single.permute(&actual);
        try testing.expectEqualSlices(u64, &stdPermute(&input), &actual);
    }
    var blocks: [3 * shake256_rate_bytes]u8 = undefined;
    random.bytes(&blocks);
    var expected_blocks = randomState(random);
    var actual_blocks = expected_blocks;
    Sha3Single.absorbBlocks(&actual_blocks, &blocks);
    var offset: usize = 0;
    while (offset < blocks.len) : (offset += shake256_rate_bytes) {
        for (0..shake256_rate_lanes) |index| {
            expected_blocks[index] ^= std.mem.readInt(u64, blocks[offset + index * lane_bytes ..][0..lane_bytes], .little);
        }
        expected_blocks = stdPermute(&expected_blocks);
    }
    try testing.expectEqualSlices(u64, &expected_blocks, &actual_blocks);

    for (0..16) |_| {
        const inputs = [2]State{ randomState(random), randomState(random) };
        var lanes: Sha3Pair.Lanes = undefined;
        for (0..state_lanes) |index| lanes[index] = .{ inputs[0][index], inputs[1][index] };
        Sha3Pair.permute(&lanes);
        inline for (0..2) |which| {
            var output: State = undefined;
            for (0..state_lanes) |index| output[index] = lanes[index][which];
            try testing.expectEqualSlices(u64, &stdPermute(&inputs[which]), &output);
        }
    }
    inline for (.{ 1, 2, 3, 4 }) |out_words| {
        const single_in = randomState(random);
        const expected_single = stdPermute(&single_in);
        var actual_single = single_in;
        Sha3Single.permuteRow0(out_words, &actual_single);
        try testing.expectEqualSlices(u64, expected_single[0..out_words], actual_single[0..out_words]);
        var actual_top = single_in;
        permuteRow0(out_words, &actual_top);
        try testing.expectEqualSlices(u64, expected_single[0..out_words], actual_top[0..out_words]);
    }
    inline for (.{ 8, 10, 12, 13, 16 }) |used_lanes| {
        inline for (.{ 2, 3, 4 }) |out_words| {
            var inputs: [2]State = .{ @splat(0), @splat(0) };
            var pair_in: [used_lanes]Sha3Pair.Pair = undefined;
            for (0..used_lanes) |idx| {
                const a = random.int(u64);
                const b = random.int(u64);
                inputs[0][idx] = a;
                inputs[1][idx] = b;
                pair_in[idx] = .{ a, b };
            }
            inputs[0][used_lanes] ^= shake_domain_byte;
            inputs[1][used_lanes] ^= shake_domain_byte;
            inputs[0][shake256_rate_lanes - 1] ^= pad_last_lane;
            inputs[1][shake256_rate_lanes - 1] ^= pad_last_lane;
            const out = Sha3Pair.permuteSingle(used_lanes, out_words, &pair_in);
            inline for (0..2) |which| {
                const expected = stdPermute(&inputs[which]);
                for (0..out_words) |idx| try testing.expectEqual(expected[idx], out[idx][which]);
            }
        }
    }
    for (0..16) |_| {
        const inputs = [3]State{ randomState(random), randomState(random), randomState(random) };
        var pair: Sha3Pair.Lanes = undefined;
        var scalar: State = inputs[2];
        for (0..state_lanes) |index| pair[index] = .{ inputs[0][index], inputs[1][index] };
        Sha3Triple.permute(&pair, &scalar);
        inline for (0..2) |which| {
            var output: State = undefined;
            for (0..state_lanes) |index| output[index] = pair[index][which];
            try testing.expectEqualSlices(u64, &stdPermute(&inputs[which]), &output);
        }
        try testing.expectEqualSlices(u64, &stdPermute(&inputs[2]), &scalar);
    }
    inline for (.{ 8, 10, 12, 13, 16 }) |used_lanes| {
        inline for (.{ 2, 3, 4 }) |out_words| {
            var inputs: [3]State = .{ @splat(0), @splat(0), @splat(0) };
            var pair_in: [used_lanes]Sha3Pair.Pair = undefined;
            var scalar_in: [used_lanes]u64 = undefined;
            for (0..used_lanes) |idx| {
                const a = random.int(u64);
                const b = random.int(u64);
                const c = random.int(u64);
                inputs[0][idx] = a;
                inputs[1][idx] = b;
                inputs[2][idx] = c;
                pair_in[idx] = .{ a, b };
                scalar_in[idx] = c;
            }
            inline for (0..3) |which| {
                inputs[which][used_lanes] ^= shake_domain_byte;
                inputs[which][shake256_rate_lanes - 1] ^= pad_last_lane;
            }
            const out = Sha3Triple.permuteSingle(used_lanes, out_words, &pair_in, &scalar_in);
            inline for (0..2) |which| {
                const expected = stdPermute(&inputs[which]);
                for (0..out_words) |idx| try testing.expectEqual(expected[idx], out.pair[idx][which]);
            }
            const expected_s = stdPermute(&inputs[2]);
            for (0..out_words) |idx| try testing.expectEqual(expected_s[idx], out.scalar[idx]);
        }
    }
}

test "NeonScalar fused and unfused equal std's Keccak-f[1600]" {
    if (!has_neon) return error.SkipZigTest;
    var prng = std.Random.DefaultPrng.init(0x6b656363_616b0003);
    const random = prng.random();
    const M = Multi(NeonScalar.lanes);
    for (0..16) |_| {
        var inputs: [NeonScalar.lanes]State = undefined;
        for (&inputs) |*input| input.* = randomState(random);
        inline for (.{ false, true }) |fuse| {
            var states = M.transpose(&inputs);
            NeonScalar.permuteInline(fuse, &states);
            const outputs = M.untranspose(&states);
            for (&inputs, &outputs) |*input, *output| {
                try testing.expectEqualSlices(u64, &stdPermute(input), output);
            }
        }
    }
    inline for (.{ 2, 3, 4 }) |out_words| {
        var inputs: [NeonScalar.lanes]State = undefined;
        for (&inputs) |*input| input.* = randomState(random);
        inline for (.{ false, true }) |fuse| {
            var states = M.transpose(&inputs);
            NeonScalar.permuteRow0(fuse, out_words, &states);
            const outputs = M.untranspose(&states);
            for (&inputs, &outputs) |*input, *output| {
                const expected = stdPermute(input);
                try testing.expectEqualSlices(u64, expected[0..out_words], output[0..out_words]);
            }
        }
    }
}

test "SHAKE256 equals std's SHAKE256 for every split of the input and output lengths" {
    var prng = std.Random.DefaultPrng.init(0x6b656363_616b0002);
    const random = prng.random();
    var input: [3 * shake256_rate_bytes + 7]u8 = undefined;
    random.bytes(&input);
    const lengths = [_]usize{ 0, 1, 7, 8, 9, 64, 135, 136, 137, 271, 272, input.len };
    for (lengths) |length| {
        for ([_]usize{ 1, 16, 32, 136, 137, 300 }) |out_length| {
            var expected: [300]u8 = undefined;
            std.crypto.hash.sha3.Shake256.hash(input[0..length], expected[0..out_length], .{});
            const split = random.uintAtMost(usize, length);
            var shake = Shake256.init();
            shake.update(input[0..split]);
            shake.update(input[split..length]);
            var actual: [300]u8 = undefined;
            shake.final(actual[0..out_length]);
            try testing.expectEqualSlices(u8, expected[0..out_length], actual[0..out_length]);
        }
    }
}

test "SHAKE256 of the empty string is the FIPS 202 example" {
    var out: [32]u8 = undefined;
    var shake = Shake256.init();
    shake.final(&out);
    var expected: [32]u8 = undefined;
    _ = try std.fmt.hexToBytes(&expected, "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f");
    try testing.expectEqualSlices(u8, &expected, &out);
}

test {
    _ = backend;
    _ = rows;
}
