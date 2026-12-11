//! WOTS+ chains (FIPS 205 algorithm 5) of every lane at once on lane_count Keccak states.
//!
//! chain runs the same steps in every lane (key generation); each step is one permutation
//! whose input is PK.seed, the chain's ADRS with the step's hash address, and the previous
//! value, so the state is rebuilt from registers every step and the value never leaves them.

const std = @import("std");
const assert = std.debug.assert;
const fault = @import("../../../fault.zig");
const keccak = @import("../../../keccak.zig");
const tweak = @import("tweak.zig");

pub fn Chains(comptime lane_count: usize, comptime n: usize) type {
    return struct {
        const T = tweak.Tweak(lane_count, n);
        pub const lanes = lane_count;
        const Value = T.Value;

        inline fn injectLanes(value: *Value, valid: usize) void {
            if (comptime !fault.enabled) return;
            for (0..valid) |lane| {
                var bytes: [n]u8 = undefined;
                T.laneBytes(value, lane, &bytes);
                fault.inject(.wots_chain, &bytes);
                T.setLaneBytes(value, lane, &bytes);
            }
        }

        /// steps applications of F from hash address start in every lane; address is the
        /// WOTS_HASH address of each lane's chain. inject marks each step's values as WOTS+
        /// chain values for the fault hook.
        pub fn chain(seed: *const T.Seed, address: *const T.AddressWords, start: u32, steps: u32, value: *Value, valid: usize, comptime inject: bool) void {
            assert(start + steps <= std.math.maxInt(u16));
            assert(valid >= 1);
            assert(valid <= lanes);
            if (steps == 0) return;
            if (T.Keccak.pairs_sha3 and (!inject or !fault.enabled)) {
                @call(.never_inline, chainPairs, .{ seed, address, start, steps, value, valid });
                return;
            }
            var hash_index = start;
            while (hash_index < start + steps) : (hash_index += 1) {
                const words = T.withHash(address, @splat(hash_index));
                value.* = T.singleValid(T.value_words, seed, &words, value, valid);
                if (inject) injectLanes(value, valid);
            }
            assert(hash_index == start + steps);
        }

        fn chainPairs(seed: *const T.Seed, address: *const T.AddressWords, start: u32, steps: u32, value: *Value, valid: usize) void {
            const used = T.value_words + tweak.address_words + T.value_words;
            const seed_w: *const [T.value_words][lanes]u64 = @ptrCast(seed);
            const adrs_w: *const [tweak.address_words][lanes]u64 = @ptrCast(address);
            const val_w: *[T.value_words][lanes]u64 = @ptrCast(value);
            const low_mask: keccak.Sha3Pair.Pair = @splat(0xffff_ffff);
            var first: usize = 0;
            while (first < valid) {
                const rem = valid - first;
                if (rem == 3 or rem >= 5) {
                    var seed_pair: [T.value_words]keccak.Sha3Pair.Pair = undefined;
                    var seed_scalar: [T.value_words]u64 = undefined;
                    inline for (0..T.value_words) |index| {
                        seed_pair[index] = seed_w[index][first..][0..2].*;
                        seed_scalar[index] = seed_w[index][first + 2];
                    }
                    var adrs_pair: [tweak.address_words]keccak.Sha3Pair.Pair = undefined;
                    var adrs_scalar: [tweak.address_words]u64 = undefined;
                    inline for (0..tweak.address_words) |index| {
                        adrs_pair[index] = adrs_w[index][first..][0..2].*;
                        adrs_scalar[index] = adrs_w[index][first + 2];
                    }
                    const adrs3_low = adrs_pair[3] & low_mask;
                    const adrs3_low_s = adrs_scalar[3] & 0xffff_ffff;
                    var val_pair: [T.value_words]keccak.Sha3Pair.Pair = undefined;
                    var val_scalar: [T.value_words]u64 = undefined;
                    inline for (0..T.value_words) |index| {
                        val_pair[index] = val_w[index][first..][0..2].*;
                        val_scalar[index] = val_w[index][first + 2];
                    }
                    var hash_index = start;
                    while (hash_index < start + steps) : (hash_index += 1) {
                        const hw = T.pairHashWord(hash_index);
                        var pair_in: [used]keccak.Sha3Pair.Pair = undefined;
                        var scalar_in: [used]u64 = undefined;
                        inline for (0..T.value_words) |index| {
                            pair_in[index] = seed_pair[index];
                            scalar_in[index] = seed_scalar[index];
                        }
                        inline for (0..tweak.address_words - 1) |index| {
                            pair_in[T.value_words + index] = adrs_pair[index];
                            scalar_in[T.value_words + index] = adrs_scalar[index];
                        }
                        pair_in[T.value_words + 3] = adrs3_low | hw;
                        scalar_in[T.value_words + 3] = adrs3_low_s | hw[0];
                        inline for (0..T.value_words) |index| {
                            pair_in[T.value_words + tweak.address_words + index] = val_pair[index];
                            scalar_in[T.value_words + tweak.address_words + index] = val_scalar[index];
                        }
                        const out_t = keccak.Sha3Triple.permuteSingleInline(used, T.value_words, &pair_in, &scalar_in);
                        val_pair = out_t.pair;
                        val_scalar = out_t.scalar;
                    }
                    assert(hash_index == start + steps);
                    inline for (0..T.value_words) |index| {
                        val_w[index][first..][0..2].* = val_pair[index];
                        val_w[index][first + 2] = val_scalar[index];
                    }
                    first += 3;
                } else {
                    var seed_pair: [T.value_words]keccak.Sha3Pair.Pair = undefined;
                    inline for (0..T.value_words) |index| {
                        seed_pair[index] = if (rem == 1) .{ seed_w[index][first], 0 } else seed_w[index][first..][0..2].*;
                    }
                    var adrs_pair: [tweak.address_words]keccak.Sha3Pair.Pair = undefined;
                    inline for (0..tweak.address_words) |index| {
                        adrs_pair[index] = if (rem == 1) .{ adrs_w[index][first], 0 } else adrs_w[index][first..][0..2].*;
                    }
                    const adrs3_low = adrs_pair[3] & low_mask;
                    var val_pair: [T.value_words]keccak.Sha3Pair.Pair = undefined;
                    inline for (0..T.value_words) |index| {
                        val_pair[index] = if (rem == 1) .{ val_w[index][first], 0 } else val_w[index][first..][0..2].*;
                    }
                    var hash_index = start;
                    while (hash_index < start + steps) : (hash_index += 1) {
                        var pair_in: [used]keccak.Sha3Pair.Pair = undefined;
                        inline for (0..T.value_words) |index| pair_in[index] = seed_pair[index];
                        inline for (0..tweak.address_words - 1) |index| pair_in[T.value_words + index] = adrs_pair[index];
                        pair_in[T.value_words + 3] = adrs3_low | T.pairHashWord(hash_index);
                        inline for (0..T.value_words) |index| pair_in[T.value_words + tweak.address_words + index] = val_pair[index];
                        val_pair = keccak.Sha3Pair.permuteSingleInline(used, T.value_words, &pair_in);
                    }
                    assert(hash_index == start + steps);
                    inline for (0..T.value_words) |index| {
                        if (rem == 1) {
                            val_w[index][first] = val_pair[index][0];
                        } else {
                            val_w[index][first..][0..2].* = val_pair[index];
                        }
                    }
                    first += 2;
                }
            }
        }
    };
}

const testing = std.testing;
const params = @import("../../params.zig");
const hash_mod = @import("../../hash.zig");
const address_mod = @import("../../address.zig");
const wots = @import("../../wots.zig");

fn expectChainsMatchScalar(comptime lane_count: usize, comptime p: params.Params, random: std.Random) !void {
    const C = Chains(lane_count, p.n);
    const T = tweak.Tweak(lane_count, p.n);
    var pk_seed: [p.n]u8 = undefined;
    random.bytes(&pk_seed);
    const context = hash_mod.Hash(p).init(&pk_seed);
    var address: address_mod.Address = .{};
    address.setLayerAddress(random.uintLessThan(u32, p.d));
    address.setTreeAddress(random.int(u64) >> 8);
    address.setTypeAndClear(.wots_hash);
    const key_pair = random.uintLessThan(u32, p.xmssLeaves());
    const chain_first = random.uintLessThan(u32, p.len());
    const words = T.addressWords(T.uniformOf(&address), @splat(key_pair), T.iota(chain_first), @splat(0));
    var inputs: [C.lanes][p.n]u8 = undefined;
    var value: T.Value = undefined;
    for (0..C.lanes) |lane| {
        random.bytes(&inputs[lane]);
        T.setLaneBytes(&value, lane, &inputs[lane]);
    }
    const w = p.w();
    const start = random.uintLessThan(u32, w);
    const steps = random.uintLessThan(u32, w - start);
    C.chain(&T.seedOf(&pk_seed), &words, start, steps, &value, C.lanes, true);
    for (0..C.lanes) |lane| {
        var lane_address = address;
        lane_address.setKeyPairAddress(key_pair);
        lane_address.setChainAddress(chain_first + @as(u32, @intCast(lane)));
        var expected = inputs[lane];
        wots.Wots(p).chain(&context, &expected, start, steps, &lane_address);
        var actual: [p.n]u8 = undefined;
        T.laneBytes(&value, lane, &actual);
        try testing.expectEqualSlices(u8, &expected, &actual);
    }
}

test "SHAKE chains of every lane equal the scalar WOTS+ chain" {
    var prng = std.Random.DefaultPrng.init(0x5a4b_e020);
    inline for (.{ params.shake_128s, params.shake_192s, params.shake_256s }) |p| {
        inline for (.{ 2, 4, 8 }) |lane_count| {
            for (0..4) |_| try expectChainsMatchScalar(lane_count, p, prng.random());
        }
    }
}
