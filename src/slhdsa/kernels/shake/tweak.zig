//! SHAKE tweakable hashes (FIPS 205 section 11.1) on lane_count Keccak states: every lane
//! hashes PK.seed || ADRS || M for its own ADRS and M.
//!
//! PK.seed (n bytes), ADRS (32 bytes) and M are whole 8-byte Keccak lanes, so the input is
//! seed, address and message words in that order, then the SHAKE padding. F, H and PRF take
//! at most 32 + 32 + 64 = 128 bytes, inside one 136-byte block at every n: one permutation per
//! hash. T_l absorbs its blocks in turn.

const std = @import("std");
const assert = std.debug.assert;
const keccak = @import("../../../keccak.zig");
const address_mod = @import("../../address.zig");

pub const word_bytes = keccak.lane_bytes;
/// ADRS as four little-endian words: layer and the high tree bytes, the low tree bytes, type
/// with key pair, chain or height with hash or index.
pub const address_words = address_mod.bytes_full / word_bytes;
const half_bits = 32;
const low_half_mask: u64 = 0xffff_ffff;
const rate_words = keccak.shake256_rate_lanes;

pub fn Tweak(comptime lane_count: usize, comptime n: usize) type {
    comptime assert(n % word_bytes == 0);
    return struct {
        pub const lanes = lane_count;
        pub const Keccak = keccak.Multi(lane_count);
        pub const Word = Keccak.Word;
        /// One ADRS word (key pair, chain, height, hash or index) per lane.
        pub const Index = @Vector(lane_count, u32);
        pub const value_words = n / word_bytes;
        pub const Value = [value_words]Word;
        pub const AddressWords = [address_words]Word;
        /// PK.seed as words, the same in every lane.
        pub const Seed = Value;
        pub const zero: Word = @splat(0);

        /// The scalar part of ADRS shared by every lane: layer, tree and type.
        pub const Uniform = struct {
            layer: u32,
            tree: u64,
            type: address_mod.Type,
        };

        pub fn uniformOf(address: *const address_mod.Address) Uniform {
            return .{ .layer = address.layer, .tree = address.tree, .type = address.type };
        }

        /// The big-endian 4-byte ADRS word of each lane as the low or high half of a lane word.
        fn indexWord(index: Index) Word {
            const swapped: @Vector(lane_count, u64) = @byteSwap(index);
            return swapped;
        }

        /// The high half of ADRS word 3 (hash or index) for hash or index value.
        pub fn hashWord(hash_or_index: Index) Word {
            return indexWord(hash_or_index) << @splat(half_bits);
        }

        /// Base ADRS words (words 0..2 with key_pair set, word 3 zero) reusable across chains/hashes.
        pub fn baseAddressWords(uniform: Uniform, key_pair: Index) AddressWords {
            var template: address_mod.Address = .{ .layer = uniform.layer, .tree = uniform.tree, .type = uniform.type };
            var bytes: [address_mod.bytes_full]u8 = undefined;
            template.toBytes(&bytes);
            var words: AddressWords = undefined;
            inline for (0..address_words) |index| {
                words[index] = @splat(std.mem.readInt(u64, bytes[index * word_bytes ..][0..word_bytes], .little));
            }
            assert(@reduce(.And, words[3] == zero));
            assert(@reduce(.And, (words[2] >> @splat(half_bits)) == zero));
            words[2] |= indexWord(key_pair) << @splat(half_bits);
            return words;
        }

        /// base with ADRS word 3 set to chain_or_height and hash_or_index.
        pub fn withChainHash(base: *const AddressWords, chain_or_height: Index, hash_or_index: Index) AddressWords {
            var out = base.*;
            out[3] = indexWord(chain_or_height) | hashWord(hash_or_index);
            return out;
        }

        /// ADRS words for per-lane key pair, chain or height, and hash or index.
        pub fn addressWords(uniform: Uniform, key_pair: Index, chain_or_height: Index, hash_or_index: Index) AddressWords {
            const base = baseAddressWords(uniform, key_pair);
            return withChainHash(&base, chain_or_height, hash_or_index);
        }

        /// words with the hash or index half of ADRS word 3 replaced.
        pub fn withHash(words: *const AddressWords, hash_or_index: Index) AddressWords {
            var out = words.*;
            out[3] = (words[3] & @as(Word, @splat(low_half_mask))) | hashWord(hash_or_index);
            return out;
        }

        pub fn seedOf(pk_seed: *const [n]u8) Seed {
            return splatBytes(pk_seed);
        }

        pub inline fn pairChainWord(chain: u32) keccak.Sha3Pair.Pair {
            return @splat(@as(u64, @byteSwap(chain)));
        }

        pub inline fn pairHashWord(hash_or_index: u32) keccak.Sha3Pair.Pair {
            return @splat(@as(u64, @byteSwap(hash_or_index)) << half_bits);
        }

        /// Single-state F, H or PRF for lane 0 when only one lane is valid.
        fn singleScalar(comptime input_words: usize, seed: *const Seed, address: *const AddressWords, input: *const [input_words]Word) Value {
            const used = value_words + address_words + input_words;
            comptime assert(used < rate_words);
            var state: keccak.State = @splat(0);
            inline for (0..value_words) |index| state[index] = seed[index][0];
            inline for (0..address_words) |index| state[value_words + index] = address[index][0];
            inline for (0..input_words) |index| state[value_words + address_words + index] = input[index][0];
            state[used] = keccak.shake_domain_byte;
            state[rate_words - 1] ^= keccak.pad_last_lane;
            keccak.permuteRow0(value_words, &state);
            var out: Value = @splat(zero);
            inline for (0..value_words) |index| {
                var lane_words: [lanes]u64 = @splat(0);
                lane_words[0] = state[index];
                out[index] = lane_words;
            }
            return out;
        }

        /// Narrow multi-state F, H or PRF for valid <= narrow_lanes on wide SIMD targets.
        fn singleNarrow(comptime narrow_lanes: usize, comptime input_words: usize, seed: *const Seed, address: *const AddressWords, input: *const [input_words]Word) Value {
            comptime assert(narrow_lanes < lanes);
            const Narrow = Tweak(narrow_lanes, n);
            var n_seed: Narrow.Seed = undefined;
            inline for (0..value_words) |index| {
                const w: [lanes]u64 = seed[index];
                n_seed[index] = w[0..narrow_lanes].*;
            }
            var n_address: Narrow.AddressWords = undefined;
            inline for (0..address_words) |index| {
                const w: [lanes]u64 = address[index];
                n_address[index] = w[0..narrow_lanes].*;
            }
            var n_input: [input_words]Narrow.Word = undefined;
            inline for (0..input_words) |index| {
                const w: [lanes]u64 = input[index];
                n_input[index] = w[0..narrow_lanes].*;
            }
            const n_out = Narrow.singleFull(input_words, &n_seed, &n_address, &n_input);
            var out: Value = @splat(zero);
            inline for (0..value_words) |index| {
                var w: [lanes]u64 = @splat(0);
                w[0..narrow_lanes].* = n_out[index];
                out[index] = w;
            }
            return out;
        }

        pub inline fn singleFull(comptime input_words: usize, seed: *const Seed, address: *const AddressWords, input: *const [input_words]Word) Value {
            const used = value_words + address_words + input_words;
            comptime assert(used < rate_words);
            var state: Keccak.States = @splat(zero);
            inline for (0..value_words) |index| state[index] = seed[index];
            inline for (0..address_words) |index| state[value_words + index] = address[index];
            inline for (0..input_words) |index| state[value_words + address_words + index] = input[index];
            state[used] = @splat(keccak.shake_domain_byte);
            state[rate_words - 1] ^= @splat(keccak.pad_last_lane);
            Keccak.permuteRow0Inline(value_words, &state);
            return state[0..value_words].*;
        }

        /// F, H or PRF of lanes 0..valid: PK.seed || ADRS || input in one block, one permutation.
        pub inline fn singleValid(comptime input_words: usize, seed: *const Seed, address: *const AddressWords, input: *const [input_words]Word, valid: usize) Value {
            assert(valid >= 1);
            assert(valid <= lanes);
            const used = value_words + address_words + input_words;
            comptime assert(used < rate_words);
            if (Keccak.pairs_sha3) {
                const seed_w: *const [value_words][lanes]u64 = @ptrCast(seed);
                const adrs_w: *const [address_words][lanes]u64 = @ptrCast(address);
                const in_w: *const [input_words][lanes]u64 = @ptrCast(input);
                var out_w: [value_words][lanes]u64 = @splat(@splat(0));
                var first: usize = 0;
                while (first < valid) {
                    const rem = valid - first;
                    if (rem == 3 or rem >= 5) {
                        var pair_in: [used]keccak.Sha3Pair.Pair = undefined;
                        var scalar_in: [used]u64 = undefined;
                        inline for (0..value_words) |index| {
                            pair_in[index] = seed_w[index][first..][0..2].*;
                            scalar_in[index] = seed_w[index][first + 2];
                        }
                        inline for (0..address_words) |index| {
                            pair_in[value_words + index] = adrs_w[index][first..][0..2].*;
                            scalar_in[value_words + index] = adrs_w[index][first + 2];
                        }
                        inline for (0..input_words) |index| {
                            pair_in[value_words + address_words + index] = in_w[index][first..][0..2].*;
                            scalar_in[value_words + address_words + index] = in_w[index][first + 2];
                        }
                        const out_t = @call(.never_inline, keccak.Sha3Triple.permuteSingle, .{ used, value_words, &pair_in, &scalar_in });
                        inline for (0..value_words) |index| {
                            out_w[index][first..][0..2].* = out_t.pair[index];
                            out_w[index][first + 2] = out_t.scalar[index];
                        }
                        first += 3;
                    } else {
                        var pair_in: [used]keccak.Sha3Pair.Pair = undefined;
                        inline for (0..value_words) |index| {
                            pair_in[index] = if (rem == 1) .{ seed_w[index][first], 0 } else seed_w[index][first..][0..2].*;
                        }
                        inline for (0..address_words) |index| {
                            pair_in[value_words + index] = if (rem == 1) .{ adrs_w[index][first], 0 } else adrs_w[index][first..][0..2].*;
                        }
                        inline for (0..input_words) |index| {
                            pair_in[value_words + address_words + index] = if (rem == 1) .{ in_w[index][first], 0 } else in_w[index][first..][0..2].*;
                        }
                        const pair_out = @call(.never_inline, keccak.Sha3Pair.permuteSingle, .{ used, value_words, &pair_in });
                        inline for (0..value_words) |index| {
                            if (rem == 1) {
                                out_w[index][first] = pair_out[index][0];
                            } else {
                                out_w[index][first..][0..2].* = pair_out[index];
                            }
                        }
                        first += 2;
                    }
                }
                var out: Value = undefined;
                inline for (0..value_words) |index| out[index] = out_w[index];
                return out;
            }
            if (valid == 1) return singleScalar(input_words, seed, address, input);
            if (lanes >= 4 and valid <= 2) return singleNarrow(2, input_words, seed, address, input);
            if (lanes >= 8 and valid <= 4) return singleNarrow(4, input_words, seed, address, input);
            return singleFull(input_words, seed, address, input);
        }

        /// F, H or PRF of every lane: PK.seed || ADRS || input in one block, one permutation.
        pub inline fn single(comptime input_words: usize, seed: *const Seed, address: *const AddressWords, input: *const [input_words]Word) Value {
            return singleValid(input_words, seed, address, input, lanes);
        }

        /// The word at position index of PK.seed || ADRS || input.
        inline fn messageWord(comptime index: usize, seed: *const Seed, address: *const AddressWords, input: []const Word) Word {
            if (index < value_words) return seed[index];
            if (index < value_words + address_words) return address[index - value_words];
            return input[index - value_words - address_words];
        }

        /// T_l of every lane over input_words words: PK.seed || ADRS || input over its blocks.
        pub fn multiBlock(comptime input_words: usize, seed: *const Seed, address: *const AddressWords, input: *const [input_words]Word) Value {
            const total = value_words + address_words + input_words;
            const full_blocks = total / rate_words;
            const tail_words = total % rate_words;
            @setEvalBranchQuota(16 * total + 1000);
            var state: Keccak.States = @splat(zero);
            inline for (0..full_blocks) |block| {
                inline for (0..rate_words) |offset| {
                    state[offset] ^= messageWord(block * rate_words + offset, seed, address, input);
                }
                Keccak.permute(&state);
            }
            inline for (0..tail_words) |offset| {
                state[offset] ^= messageWord(full_blocks * rate_words + offset, seed, address, input);
            }
            state[tail_words] ^= @splat(keccak.shake_domain_byte);
            state[rate_words - 1] ^= @splat(keccak.pad_last_lane);
            Keccak.permuteRow0(value_words, &state);
            return state[0..value_words].*;
        }

        /// Streaming T_l absorber across all lanes: avoids materializing [len]Value on the stack.
        pub const Sponge = struct {
            state: Keccak.States,
            pos: usize,
            valid: usize,

            pub fn init(seed: *const Seed, address: *const AddressWords, valid: usize) Sponge {
                assert(valid >= 1);
                assert(valid <= lanes);
                var state: Keccak.States = @splat(zero);
                inline for (0..value_words) |index| state[index] = seed[index];
                inline for (0..address_words) |index| state[value_words + index] = address[index];
                return .{ .state = state, .pos = value_words + address_words, .valid = valid };
            }

            pub fn absorbValue(self: *Sponge, value: *const Value) void {
                inline for (0..value_words) |index| {
                    self.state[self.pos] ^= value[index];
                    self.pos += 1;
                    if (self.pos == rate_words) {
                        Keccak.permuteValid(&self.state, self.valid);
                        self.pos = 0;
                    }
                }
            }

            pub fn finish(self: *Sponge) Value {
                assert(self.pos < rate_words);
                self.state[self.pos] ^= @splat(keccak.shake_domain_byte);
                self.state[rate_words - 1] ^= @splat(keccak.pad_last_lane);
                Keccak.permuteRow0Valid(value_words, &self.state, self.valid);
                return self.state[0..value_words].*;
            }
        };

        /// Streaming T_l absorber on one Sha3Pair (2 lanes) so WOTS+ leaf generation stays in NEON registers.
        pub const PairSponge = struct {
            state: keccak.Sha3Pair.Lanes,
            pos: usize,

            pub fn init(seed: *const [value_words]keccak.Sha3Pair.Pair, address: *const [address_words]keccak.Sha3Pair.Pair) PairSponge {
                var state: keccak.Sha3Pair.Lanes = @splat(@splat(0));
                inline for (0..value_words) |index| state[index] = seed[index];
                inline for (0..address_words) |index| state[value_words + index] = address[index];
                return .{ .state = state, .pos = value_words + address_words };
            }

            pub fn absorbValue(self: *PairSponge, value: *const [value_words]keccak.Sha3Pair.Pair) void {
                inline for (0..value_words) |index| {
                    self.state[self.pos] ^= value[index];
                    self.pos += 1;
                    if (self.pos == rate_words) {
                        @call(.never_inline, keccak.Sha3Pair.permute, .{&self.state});
                        self.pos = 0;
                    }
                }
            }

            pub fn finish(self: *PairSponge) [value_words]keccak.Sha3Pair.Pair {
                assert(self.pos < rate_words);
                self.state[self.pos] ^= @as(keccak.Sha3Pair.Pair, @splat(keccak.shake_domain_byte));
                self.state[rate_words - 1] ^= @as(keccak.Sha3Pair.Pair, @splat(keccak.pad_last_lane));
                @call(.never_inline, keccak.Sha3Pair.permuteRow0, .{ value_words, &self.state });
                return self.state[0..value_words].*;
            }
        };

        /// Streaming T_l absorber on one Sha3Triple (2 NEON + 1 scalar lane).
        pub const TripleSponge = struct {
            pair: keccak.Sha3Pair.Lanes,
            scalar: keccak.State,
            pos: usize,

            pub fn init(
                seed_pair: *const [value_words]keccak.Sha3Pair.Pair,
                adrs_pair: *const [address_words]keccak.Sha3Pair.Pair,
                seed_scalar: *const [value_words]u64,
                adrs_scalar: *const [address_words]u64,
            ) TripleSponge {
                var pair: keccak.Sha3Pair.Lanes = @splat(@splat(0));
                var scalar: keccak.State = @splat(0);
                inline for (0..value_words) |index| {
                    pair[index] = seed_pair[index];
                    scalar[index] = seed_scalar[index];
                }
                inline for (0..address_words) |index| {
                    pair[value_words + index] = adrs_pair[index];
                    scalar[value_words + index] = adrs_scalar[index];
                }
                return .{ .pair = pair, .scalar = scalar, .pos = value_words + address_words };
            }

            pub fn absorbValue(
                self: *TripleSponge,
                val_pair: *const [value_words]keccak.Sha3Pair.Pair,
                val_scalar: *const [value_words]u64,
            ) void {
                inline for (0..value_words) |index| {
                    self.pair[self.pos] ^= val_pair[index];
                    self.scalar[self.pos] ^= val_scalar[index];
                    self.pos += 1;
                    if (self.pos == rate_words) {
                        @call(.never_inline, keccak.Sha3Triple.permute, .{ &self.pair, &self.scalar });
                        self.pos = 0;
                    }
                }
            }

            pub fn finish(self: *TripleSponge) keccak.Sha3Triple.SingleOut(value_words) {
                assert(self.pos < rate_words);
                self.pair[self.pos] ^= @as(keccak.Sha3Pair.Pair, @splat(keccak.shake_domain_byte));
                self.pair[rate_words - 1] ^= @as(keccak.Sha3Pair.Pair, @splat(keccak.pad_last_lane));
                self.scalar[self.pos] ^= keccak.shake_domain_byte;
                self.scalar[rate_words - 1] ^= keccak.pad_last_lane;
                @call(.never_inline, keccak.Sha3Triple.permuteRow0, .{ value_words, &self.pair, &self.scalar });
                return .{
                    .pair = self.pair[0..value_words].*,
                    .scalar = self.scalar[0..value_words].*,
                };
            }
        };

        /// Lane lane of value as n bytes.
        pub fn laneBytes(value: *const Value, lane: usize, out: *[n]u8) void {
            assert(lane < lanes);
            inline for (0..value_words) |index| {
                const lane_words: [lanes]u64 = value[index];
                std.mem.writeInt(u64, out[index * word_bytes ..][0..word_bytes], lane_words[lane], .little);
            }
        }

        pub fn setLaneBytes(value: *Value, lane: usize, bytes: *const [n]u8) void {
            assert(lane < lanes);
            inline for (0..value_words) |index| {
                var lane_words: [lanes]u64 = value[index];
                lane_words[lane] = std.mem.readInt(u64, bytes[index * word_bytes ..][0..word_bytes], .little);
                value[index] = lane_words;
            }
        }

        /// The value whose lane i is rows[i].
        pub fn transposeBytes(rows: *const [lanes]*const [n]u8) Value {
            var columns: [value_words][lanes]u64 = undefined;
            for (rows, 0..) |row, lane| {
                inline for (0..value_words) |index| {
                    columns[index][lane] = std.mem.readInt(u64, row[index * word_bytes ..][0..word_bytes], .little);
                }
            }
            var value: Value = undefined;
            inline for (0..value_words) |index| value[index] = columns[index];
            return value;
        }

        /// The same n bytes in every lane.
        pub fn splatBytes(bytes: *const [n]u8) Value {
            var value: Value = undefined;
            inline for (0..value_words) |index| {
                value[index] = @splat(std.mem.readInt(u64, bytes[index * word_bytes ..][0..word_bytes], .little));
            }
            return value;
        }

        pub fn laneIndex(index: Index, lane: usize) u32 {
            assert(lane < lanes);
            const lane_words: [lanes]u32 = index;
            return lane_words[lane];
        }

        pub fn iota(first: u32) Index {
            return @as(Index, @splat(first)) +% std.simd.iota(u32, lanes);
        }
    };
}

const testing = std.testing;
const hash_mod = @import("../../hash.zig");
const params = @import("../../params.zig");

fn randomIndex(comptime T: type, random: std.Random) T.Index {
    var words: [T.lanes]u32 = undefined;
    for (&words) |*word| word.* = random.int(u32);
    return words;
}

fn laneAddress(comptime T: type, base: address_mod.Address, key_pairs: T.Index, chains: T.Index, hashes: T.Index, lane: usize) address_mod.Address {
    var address = base;
    address.key_pair = T.laneIndex(key_pairs, lane);
    address.chain_or_height = T.laneIndex(chains, lane);
    address.hash_or_index = T.laneIndex(hashes, lane);
    return address;
}

fn expectTweakMatchesHash(comptime lane_count: usize, comptime p: params.Params, random: std.Random) !void {
    const T = Tweak(lane_count, p.n);
    var pk_seed: [p.n]u8 = undefined;
    random.bytes(&pk_seed);
    const context = hash_mod.Hash(p).init(&pk_seed);
    const seed = T.seedOf(&pk_seed);
    var address: address_mod.Address = .{};
    address.setLayerAddress(random.uintLessThan(u32, p.d));
    address.setTreeAddress(random.int(u64));
    address.setTypeAndClear(.tree);
    const key_pairs = randomIndex(T, random);
    const chains = randomIndex(T, random);
    const hashes = randomIndex(T, random);
    const words = T.addressWords(T.uniformOf(&address), key_pairs, chains, hashes);
    var inputs: [T.lanes][3 * p.n]u8 = undefined;
    var input: [3 * T.value_words]T.Word = undefined;
    for (&inputs, 0..) |*bytes, lane| {
        random.bytes(bytes);
        for (0..3) |part| T.setLaneBytes(input[part * T.value_words ..][0..T.value_words], lane, bytes[part * p.n ..][0..p.n]);
    }
    const f_out = T.single(T.value_words, &seed, &words, input[0..T.value_words]);
    const h_out = T.single(2 * T.value_words, &seed, &words, input[0 .. 2 * T.value_words]);
    const t_out = T.multiBlock(3 * T.value_words, &seed, &words, &input);
    for (0..T.lanes) |lane| {
        const lane_address = laneAddress(T, address, key_pairs, chains, hashes, lane);
        var expected: [p.n]u8 = undefined;
        var actual: [p.n]u8 = undefined;
        context.f(&lane_address, inputs[lane][0..p.n], &expected);
        T.laneBytes(&f_out, lane, &actual);
        try testing.expectEqualSlices(u8, &expected, &actual);
        context.h(&lane_address, inputs[lane][0..p.n], inputs[lane][p.n .. 2 * p.n], &expected);
        T.laneBytes(&h_out, lane, &actual);
        try testing.expectEqualSlices(u8, &expected, &actual);
        context.t(&lane_address, &inputs[lane], &expected);
        T.laneBytes(&t_out, lane, &actual);
        try testing.expectEqualSlices(u8, &expected, &actual);
    }
}

/// T_len over every chain end, the longest T_l, crossing many block boundaries.
fn expectLongTweak(comptime lane_count: usize, comptime p: params.Params, random: std.Random) !void {
    const T = Tweak(lane_count, p.n);
    const words_count = comptime p.len() * T.value_words;
    var pk_seed: [p.n]u8 = undefined;
    random.bytes(&pk_seed);
    const context = hash_mod.Hash(p).init(&pk_seed);
    var address: address_mod.Address = .{};
    address.setTreeAddress(random.int(u64));
    address.setTypeAndClear(.wots_pk);
    const key_pairs = randomIndex(T, random);
    const words = T.addressWords(T.uniformOf(&address), key_pairs, @splat(0), @splat(0));
    var input: [words_count]T.Word = undefined;
    for (&input) |*word| {
        var lane_words: [T.lanes]u64 = undefined;
        for (&lane_words) |*lane_word| lane_word.* = random.int(u64);
        word.* = lane_words;
    }
    const out = T.multiBlock(words_count, &T.seedOf(&pk_seed), &words, &input);
    for (0..T.lanes) |lane| {
        var lane_address = address;
        lane_address.key_pair = T.laneIndex(key_pairs, lane);
        var bytes: [words_count * word_bytes]u8 = undefined;
        for (0..words_count) |index| {
            const lane_words: [T.lanes]u64 = input[index];
            std.mem.writeInt(u64, bytes[index * word_bytes ..][0..word_bytes], lane_words[lane], .little);
        }
        var expected: [p.n]u8 = undefined;
        context.t(&lane_address, &bytes, &expected);
        var actual: [p.n]u8 = undefined;
        T.laneBytes(&out, lane, &actual);
        try testing.expectEqualSlices(u8, &expected, &actual);
    }
}

test "multi-state F, H and T_l equal the scalar SHAKE tweakable hashes for every n" {
    var prng = std.Random.DefaultPrng.init(0x5a4b_e001);
    inline for (.{ params.shake_128s, params.shake_192s, params.shake_256s }) |p| {
        inline for (.{ 2, 4, 8 }) |lane_count| {
            for (0..4) |_| try expectTweakMatchesHash(lane_count, p, prng.random());
            try expectLongTweak(lane_count, p, prng.random());
        }
    }
    // Verify singleValid across partial valid counts and streaming Sponge against multiBlock.
    // Every combination inlines its rounds into this one test body.
    @setEvalBranchQuota(200_000);
    inline for (.{ params.shake_128s, params.shake_192s, params.shake_256s }) |p| {
        inline for (.{ 2, 4, 8 }) |lane_count| {
            const T = Tweak(lane_count, p.n);
            var pk_seed: [p.n]u8 = undefined;
            prng.random().bytes(&pk_seed);
            const seed = T.seedOf(&pk_seed);
            var address: address_mod.Address = .{};
            address.setTypeAndClear(.tree);
            const words = T.addressWords(T.uniformOf(&address), randomIndex(T, prng.random()), randomIndex(T, prng.random()), randomIndex(T, prng.random()));
            var input: [2 * T.value_words]T.Word = undefined;
            for (&input) |*w| {
                var lw: [T.lanes]u64 = undefined;
                for (&lw) |*v| v.* = prng.random().int(u64);
                w.* = lw;
            }
            const full_f = T.single(T.value_words, &seed, &words, input[0..T.value_words]);
            const full_h = T.single(2 * T.value_words, &seed, &words, &input);
            for (1..lane_count + 1) |valid| {
                const part_f = T.singleValid(T.value_words, &seed, &words, input[0..T.value_words], valid);
                const part_h = T.singleValid(2 * T.value_words, &seed, &words, &input, valid);
                for (0..valid) |lane| {
                    var a: [p.n]u8 = undefined;
                    var b: [p.n]u8 = undefined;
                    T.laneBytes(&full_f, lane, &a);
                    T.laneBytes(&part_f, lane, &b);
                    try testing.expectEqualSlices(u8, &a, &b);
                    T.laneBytes(&full_h, lane, &a);
                    T.laneBytes(&part_h, lane, &b);
                    try testing.expectEqualSlices(u8, &a, &b);
                }
            }
            // Verify streaming Sponge matches multiBlock across 7 values (crossing rate boundary).
            var sponge_inputs: [7 * T.value_words]T.Word = undefined;
            for (&sponge_inputs) |*w| {
                var lw: [T.lanes]u64 = undefined;
                for (&lw) |*v| v.* = prng.random().int(u64);
                w.* = lw;
            }
            const expected_t = T.multiBlock(7 * T.value_words, &seed, &words, &sponge_inputs);
            for (1..lane_count + 1) |valid| {
                var sponge = T.Sponge.init(&seed, &words, valid);
                for (0..7) |chunk| {
                    const val: T.Value = sponge_inputs[chunk * T.value_words ..][0..T.value_words].*;
                    sponge.absorbValue(&val);
                }
                const actual_t = sponge.finish();
                for (0..valid) |lane| {
                    var a: [p.n]u8 = undefined;
                    var b: [p.n]u8 = undefined;
                    T.laneBytes(&expected_t, lane, &a);
                    T.laneBytes(&actual_t, lane, &b);
                    try testing.expectEqualSlices(u8, &a, &b);
                }
            }
        }
    }
}
