//! WOTS+ chains (FIPS 205 algorithm 5) of every lane at once on a hash engine.
//!
//! chain runs the same steps in every lane (key generation); chainLanes gives each lane its
//! own start and step count (signing and verification), holding finished lanes. On SHA
//! stream engines with n = 16 the chain stays in each stream's packed form between steps:
//! the next block's words are two byte shuffles of the digest, so only the chain's ends are
//! transposed.

const std = @import("std");
const assert = std.debug.assert;
const fault = @import("../../fault.zig");
const sha256 = @import("../../sha256.zig");
const sha512 = @import("../../sha512.zig");
const engine = @import("engine.zig");
const tweak = @import("tweak.zig");

/// ADRSc words uniform across chain lanes: layer, tree and type with the key pair's high half.
pub const rounds_uniform = 3;
const half_bits = 16;
const byte_bits = 8;
const word_bytes = 4;
/// SHA-256 stream packed chain supports every FIPS 205 security level (n = 16, 24, 32).
pub fn Chains(comptime E: type, comptime n: usize) type {
    return struct {
        const T = tweak.Tweak(E, n);
        pub const lanes = E.lanes;
        const Word = T.Word;
        const Value = T.Value;
        pub const packed_streams = @hasDecl(E, "arch");

        inline fn injectLanes(value: *Value, active: Word, valid: usize) void {
            if (comptime !fault.enabled) return;
            for (0..valid) |lane| {
                if (T.laneWord(active, lane) == 0) continue;
                var bytes: [n]u8 = undefined;
                T.laneBytes(value, lane, &bytes);
                fault.inject(.wots_chain, &bytes);
                T.setLaneBytes(value, lane, &bytes);
            }
        }

        fn hashAddressWord(hash_index: Word) Word {
            return hash_index << @splat(half_bits);
        }

        /// steps applications of F from hash address start in every lane; address is the
        /// WOTS_HASH address of each lane's chain with hash address 0.
        /// inject marks each step's values as WOTS+ chain values for the fault hook; a PRF run
        /// as one step from hash address 0 passes false.
        pub fn chain(prefix: *const engine.RoundsPrefix, address: *const T.AddressWords, start: u32, steps: u32, value: *Value, valid: usize, comptime inject: bool) void {
            assert(start + steps <= std.math.maxInt(u16));
            assert(valid >= 1);
            assert(valid <= lanes);
            if (packed_streams) return Packed.run(prefix, address, @splat(start), @splat(steps), value, valid, inject);
            if (steps == 0) return;
            var words = address.*;
            const all: Word = @splat(1);
            if (comptime E.supports_vector_prefix) {
                assert(prefix.rounds_done == rounds_uniform);
                if (steps == 1) {
                    words[5] = hashAddressWord(@splat(start));
                    value.* = T.singleAfterScalarStep(T.value_words, rounds_uniform, prefix, &words, value);
                    if (inject) injectLanes(value, all, valid);
                    return;
                }
                if (comptime lanes <= 16 and n <= 24) {
                    const after_3 = E.advanceScalarPrefix(&prefix.working, words[3], 3);
                    const after_4 = E.advanceRound(&after_3, words[4], 4);
                    for (start..start + steps) |hash_index| {
                        words[5] = hashAddressWord(@splat(@intCast(hash_index)));
                        value.* = T.singleAfterState(T.value_words, 5, &after_4, &prefix.midstate, &words, value);
                        if (inject) injectLanes(value, all, valid);
                    }
                    return;
                }
                for (start..start + steps) |hash_index| {
                    words[5] = hashAddressWord(@splat(@intCast(hash_index)));
                    value.* = T.singleAfterScalarStep(T.value_words, rounds_uniform, prefix, &words, value);
                    if (inject) injectLanes(value, all, valid);
                }
                return;
            }
            for (start..start + steps) |hash_index| {
                words[5] = hashAddressWord(@splat(@intCast(hash_index)));
                value.* = T.single(T.value_words, rounds_uniform, prefix, &words, value);
                if (inject) injectLanes(value, all, valid);
            }
        }

        /// Lane i runs steps[i] applications of F from hash address starts[i].
        pub fn chainLanes(prefix: *const engine.RoundsPrefix, address: *const T.AddressWords, starts: Word, steps: Word, value: *Value, valid: usize) void {
            assert(@reduce(.Max, starts +% steps) <= std.math.maxInt(u16));
            assert(valid >= 1);
            assert(valid <= lanes);
            if (packed_streams) return Packed.run(prefix, address, starts, steps, value, valid, true);
            const steps_max = @reduce(.Max, steps);
            if (steps_max == 0) return;
            var words = address.*;
            if (comptime E.supports_vector_prefix and lanes <= 16) {
                assert(prefix.rounds_done == rounds_uniform);
                const after_3 = E.advanceScalarPrefix(&prefix.working, words[3], 3);
                const after_4 = E.advanceRound(&after_3, words[4], 4);
                var step: u32 = 0;
                while (step < steps_max) : (step += 1) {
                    const step_word: Word = @splat(step);
                    words[5] = hashAddressWord(starts +% step_word);
                    const next = T.singleAfterState(T.value_words, 5, &after_4, &prefix.midstate, &words, value);
                    const active = step_word < steps;
                    inline for (0..T.value_words) |index| value[index] = @select(u32, active, next[index], value[index]);
                    injectLanes(value, @select(u32, active, @as(Word, @splat(1)), @as(Word, @splat(0))), valid);
                }
                return;
            }
            var step: u32 = 0;
            while (step < steps_max) : (step += 1) {
                const step_word: Word = @splat(step);
                words[5] = hashAddressWord(starts +% step_word);
                const next = T.single(T.value_words, rounds_uniform, prefix, &words, value);
                const active = step_word < steps;
                inline for (0..T.value_words) |index| value[index] = @select(u32, active, next[index], value[index]);
                injectLanes(value, @select(u32, active, @as(Word, @splat(1)), @as(Word, @splat(0))), valid);
            }
        }

        /// The F chain in each stream's packed form: block vectors 0 and 3 are fixed per
        /// chain, vectors 1 and 2 are byte shuffles of the digest words a, b, c, d.
        pub const Packed = struct {
            const arch = E.arch;
            const Vector = arch.Vector;
            const Bytes = @Vector(16, u8);
            const final_block = T.singleBlock(T.value_words);
            const zero_bytes: Bytes = @splat(0);
            const has_high = n > 16;
            /// Byte j of digest word i is byte 4i + j of the little-endian vector {w0, w1, w2, w3}.
            const none: i32 = -1;
            const vector1_mask = shuffleMask(.{ none, none, none, none, 2, 3, none, none, 6, 7, 0, 1, 10, 11, 4, 5 });
            const vector2_mask_16 = shuffleMask(.{ 14, 15, 8, 9, none, none, 12, 13, none, none, none, none, none, none, none, none });
            const vector2_mask_24 = [16]i32{ 14, 15, 8, 9, ~@as(i32, 2), ~@as(i32, 3), 12, 13, ~@as(i32, 6), ~@as(i32, 7), ~@as(i32, 0), ~@as(i32, 1), 0, 0, ~@as(i32, 4), ~@as(i32, 5) };
            const vector2_mask_32 = [16]i32{ 14, 15, 8, 9, ~@as(i32, 2), ~@as(i32, 3), 12, 13, ~@as(i32, 6), ~@as(i32, 7), ~@as(i32, 0), ~@as(i32, 1), ~@as(i32, 10), ~@as(i32, 11), ~@as(i32, 4), ~@as(i32, 5) };
            const vector3_mask_32 = shuffleMask(.{ 14, 15, 8, 9, none, none, 12, 13, none, none, none, none, none, none, none, none });
            const padding_word: u32 = @as(u32, sha256.padding_byte) << byte_bits;
            const length_bits: u64 = final_block.messageBits();
            const length_hi: u32 = @truncate(length_bits >> 32);
            const length_lo: u32 = @truncate(length_bits);

            fn shuffleMask(comptime sources: [16]i32) [16]i32 {
                var mask: [16]i32 = undefined;
                for (&mask, sources) |*index, source| index.* = if (source < 0) ~@as(i32, 0) else source;
                return mask;
            }

            pub inline fn digestLow(state: arch.Packed) Vector {
                if (arch == sha256.x86) return @shuffle(u32, state.abef, state.cdgh, [4]i32{ 3, 2, ~@as(i32, 3), ~@as(i32, 2) });
                return state.abcd;
            }

            pub inline fn digestHigh(state: arch.Packed) Vector {
                if (arch == sha256.x86) return @shuffle(u32, state.abef, state.cdgh, [4]i32{ 1, 0, ~@as(i32, 1), ~@as(i32, 0) });
                return state.efgh;
            }

            /// Precomputes the block tail (v1 without w4/hash_word, v2, v3) for a fixed digest.
            pub fn blockTail(d0: Vector, d1: Vector) [3]Vector {
                const bytes0: Bytes = @bitCast(d0);
                const v1_base: Vector = @bitCast(@shuffle(u8, bytes0, zero_bytes, vector1_mask));
                if (n == 16) {
                    const vector2: Vector = @bitCast(@shuffle(u8, bytes0, zero_bytes, vector2_mask_16));
                    return .{ v1_base, vector2 | Vector{ 0, padding_word, 0, 0 }, Vector{ 0, 0, length_hi, length_lo } };
                } else if (n == 24) {
                    const bytes1: Bytes = @bitCast(d1);
                    const vector2_raw: Vector = @bitCast(@shuffle(u8, bytes0, bytes1, vector2_mask_24));
                    const v2 = (vector2_raw & Vector{ 0xffff_ffff, 0xffff_ffff, 0xffff_ffff, 0xffff_0000 }) | Vector{ 0, 0, 0, padding_word };
                    return .{ v1_base, v2, Vector{ 0, 0, length_hi, length_lo } };
                } else {
                    comptime assert(n == 32);
                    const bytes1: Bytes = @bitCast(d1);
                    const v2: Vector = @bitCast(@shuffle(u8, bytes0, bytes1, vector2_mask_32));
                    const vector3: Vector = @bitCast(@shuffle(u8, bytes1, zero_bytes, vector3_mask_32));
                    return .{ v1_base, v2, vector3 | Vector{ 0, padding_word, length_hi, length_lo } };
                }
            }

            pub fn blockWords(w0: Vector, w4: u32, d0: Vector, d1: Vector, hash_word: u32) arch.BlockWords {
                const tail = blockTail(d0, d1);
                return .{ w0, tail[0] | Vector{ w4, hash_word, 0, 0 }, tail[1], tail[2] };
            }

            /// Single-block SHA-256 H(PK.seed, ADRS, left || right) words for category 1 (n == 16).
            pub inline fn hBlockWords256(w0: Vector, w4: u32, left: Vector, right: Vector, hash_word: u32) arch.BlockWords {
                comptime assert(n == 16);
                const h_length_bits: u64 = comptime T.singleBlock(2 * T.value_words).messageBits();
                const h_length_hi: u32 = @truncate(h_length_bits >> 32);
                const h_length_lo: u32 = @truncate(h_length_bits);
                const lb: Bytes = @bitCast(left);
                const rb: Bytes = @bitCast(right);
                const v1_base: Vector = @bitCast(@shuffle(u8, lb, zero_bytes, vector1_mask));
                const v2: Vector = @bitCast(@shuffle(u8, lb, rb, vector2_mask_32));
                const v3_base: Vector = @bitCast(@shuffle(u8, rb, zero_bytes, vector3_mask_32));
                return .{ w0, v1_base | Vector{ w4, hash_word, 0, 0 }, v2, v3_base | Vector{ 0, padding_word, h_length_hi, h_length_lo } };
            }

            pub fn writeDigestBytes(d0: Vector, d1: Vector, out: *[n]u8) void {
                inline for (0..4) |index| std.mem.writeInt(u32, out[index * word_bytes ..][0..word_bytes], d0[index], .big);
                if (has_high) {
                    inline for (4..T.value_words) |index| std.mem.writeInt(u32, out[index * word_bytes ..][0..word_bytes], d1[index - 4], .big);
                }
            }

            pub fn readDigestBytes(bytes: *const [n]u8, d0: *Vector, d1: *Vector) void {
                var lo: [4]u32 = undefined;
                inline for (0..4) |index| lo[index] = std.mem.readInt(u32, bytes[index * word_bytes ..][0..word_bytes], .big);
                d0.* = lo;
                if (has_high) {
                    var hi: [4]u32 = @splat(0);
                    inline for (4..T.value_words) |index| hi[index - 4] = std.mem.readInt(u32, bytes[index * word_bytes ..][0..word_bytes], .big);
                    d1.* = hi;
                }
            }

            fn storeValue(d0: *const [lanes]Vector, d1: *const [lanes]Vector, value: *Value) void {
                inline for (0..4) |index| {
                    var word: [lanes]u32 = undefined;
                    inline for (0..lanes) |lane| word[lane] = d0[lane][index];
                    value[index] = word;
                }
                if (has_high) {
                    inline for (4..T.value_words) |index| {
                        var word: [lanes]u32 = undefined;
                        inline for (0..lanes) |lane| word[lane] = d1[lane][index - 4];
                        value[index] = word;
                    }
                }
            }

            fn run(prefix: *const engine.RoundsPrefix, address: *const T.AddressWords, starts: Word, steps: Word, value: *Value, valid: usize, comptime inject: bool) void {
                comptime assert(final_block.dataWordsCount() == 6 + T.value_words);
                const midstate = arch.pack(&prefix.midstate);
                var fixed_w0: [lanes]Vector = undefined;
                var fixed_w4: [lanes]u32 = undefined;
                var after_quad0: [lanes]arch.Packed = undefined;
                var d0: [lanes]Vector = undefined;
                var d1: [lanes]Vector = @splat(@splat(0));
                inline for (0..lanes) |lane| {
                    fixed_w0[lane] = .{ address[0][lane], address[1][lane], address[2][lane], address[3][lane] };
                    fixed_w4[lane] = address[4][lane];
                    after_quad0[lane] = arch.quad0(midstate, fixed_w0[lane]);
                    d0[lane] = .{ value[0][lane], value[1][lane], value[2][lane], value[3][lane] };
                    if (has_high) {
                        var hi: [4]u32 = @splat(0);
                        inline for (4..T.value_words) |index| hi[index - 4] = value[index][lane];
                        d1[lane] = hi;
                    }
                }
                const starts_array: [lanes]u32 = starts;
                const steps_array: [lanes]u32 = steps;
                const steps_max = @reduce(.Max, steps);
                var step: u32 = 0;
                while (step < steps_max) : (step += 1) {
                    var words: [lanes]arch.BlockWords = undefined;
                    inline for (0..lanes) |lane| {
                        words[lane] = blockWords(fixed_w0[lane], fixed_w4[lane], d0[lane], d1[lane], (starts_array[lane] +% step) << half_bits);
                    }
                    var states: [lanes]arch.Packed = undefined;
                    arch.compressStreamsAfterQuad0Uniform(lanes, midstate, &after_quad0, &words, &states);
                    inline for (0..lanes) |lane| {
                        if (step < steps_array[lane]) {
                            d0[lane] = digestLow(states[lane]);
                            if (has_high) d1[lane] = digestHigh(states[lane]);
                        }
                    }
                    if (fault.enabled and inject) injectStreams(.wots_chain, &d0, &d1, &steps_array, step, valid);
                }
                storeValue(&d0, &d1, value);
            }

            /// Fused PRF + WOTS+ chain + optional signature capture across all chains of a key-pair batch.
            /// Precomputes quad 0 once for PRF and once for WOTS_HASH (shared across every chain and step).
            pub const WotsBatch = struct {
                midstate: arch.Packed,
                prf_w0: [lanes]Vector,
                hash_w0: [lanes]Vector,
                prf_quad0: [lanes]arch.Packed,
                hash_quad0: [lanes]arch.Packed,
                sk_tail: [3]Vector,

                pub fn init(midstate_raw: *const sha256.State, prf_address: *const T.AddressWords, hash_address: *const T.AddressWords, sk_seed: *const Value) WotsBatch {
                    const midstate = arch.pack(midstate_raw);
                    const sk_d0: Vector = .{ sk_seed[0][0], sk_seed[1][0], sk_seed[2][0], sk_seed[3][0] };
                    var sk_d1: Vector = @splat(0);
                    if (has_high) {
                        var hi: [4]u32 = @splat(0);
                        inline for (4..T.value_words) |index| hi[index - 4] = sk_seed[index][0];
                        sk_d1 = hi;
                    }
                    var batch: WotsBatch = .{
                        .midstate = midstate,
                        .prf_w0 = undefined,
                        .hash_w0 = undefined,
                        .prf_quad0 = undefined,
                        .hash_quad0 = undefined,
                        .sk_tail = blockTail(sk_d0, sk_d1),
                    };
                    inline for (0..lanes) |lane| {
                        batch.prf_w0[lane] = .{ prf_address[0][lane], prf_address[1][lane], prf_address[2][lane], prf_address[3][lane] };
                        batch.hash_w0[lane] = .{ hash_address[0][lane], hash_address[1][lane], hash_address[2][lane], hash_address[3][lane] };
                        batch.prf_quad0[lane] = arch.quad0(midstate, batch.prf_w0[lane]);
                        batch.hash_quad0[lane] = arch.quad0(midstate, batch.hash_w0[lane]);
                    }
                    return batch;
                }

                fn runChainPacked(
                    self: *const WotsBatch,
                    comptime capturing: bool,
                    chain_index: u32,
                    steps: u32,
                    capture_step: if (capturing) u32 else void,
                    capture_lane: if (capturing) usize else void,
                    capture_out: if (capturing) *[n]u8 else void,
                    valid: usize,
                    d0: *[lanes]Vector,
                    d1: *[lanes]Vector,
                ) void {
                    assert(chain_index <= std.math.maxInt(u16));
                    assert(steps <= std.math.maxInt(u16));
                    assert(valid >= 1 and valid <= lanes);
                    const w4 = chain_index << half_bits;
                    var words: [lanes]arch.BlockWords = undefined;
                    inline for (0..lanes) |lane| {
                        words[lane] = .{ self.prf_w0[lane], self.sk_tail[0] | Vector{ w4, 0, 0, 0 }, self.sk_tail[1], self.sk_tail[2] };
                    }
                    var states: [lanes]arch.Packed = undefined;
                    if (comptime !has_high and @hasDecl(arch, "compressStreamsAfterQuad0UniformLow")) {
                        arch.compressStreamsAfterQuad0UniformLow(lanes, self.midstate, &self.prf_quad0, &words, &states);
                    } else {
                        arch.compressStreamsAfterQuad0Uniform(lanes, self.midstate, &self.prf_quad0, &words, &states);
                    }
                    inline for (0..lanes) |lane| {
                        d0[lane] = digestLow(states[lane]);
                        if (has_high) d1[lane] = digestHigh(states[lane]);
                    }
                    if (capturing and capture_step == 0) {
                        writeDigestBytes(d0[capture_lane], d1[capture_lane], capture_out);
                    }
                    const all_steps: [lanes]u32 = @splat(steps);
                    var step: u32 = 0;
                    while (step < steps) : (step += 1) {
                        const hash_word = step << half_bits;
                        inline for (0..lanes) |lane| {
                            words[lane] = blockWords(self.hash_w0[lane], w4, d0[lane], d1[lane], hash_word);
                        }
                        if (capturing) {
                            arch.compressStreamsAfterQuad0Uniform(lanes, self.midstate, &self.hash_quad0, &words, &states);
                        } else if (comptime !has_high and @hasDecl(arch, "compressStreamsAfterQuad0UniformLowInline")) {
                            arch.compressStreamsAfterQuad0UniformLowInline(lanes, self.midstate, &self.hash_quad0, &words, &states);
                        } else {
                            arch.compressStreamsAfterQuad0UniformInline(lanes, self.midstate, &self.hash_quad0, &words, &states);
                        }
                        inline for (0..lanes) |lane| {
                            d0[lane] = digestLow(states[lane]);
                            if (has_high) d1[lane] = digestHigh(states[lane]);
                        }
                        if (fault.enabled) injectStreams(.wots_chain, d0, d1, &all_steps, step, valid);
                        if (capturing and capture_step == step + 1) {
                            writeDigestBytes(d0[capture_lane], d1[capture_lane], capture_out);
                        }
                    }
                }

                pub fn runChain(self: *const WotsBatch, chain_index: u32, steps: u32, capture_step: ?u32, capture_lane: usize, capture_out: ?*[n]u8, valid: usize, end: *Value) void {
                    var d0: [lanes]Vector = undefined;
                    var d1: [lanes]Vector = @splat(@splat(0));
                    if (capture_step) |target_step| {
                        self.runChainPacked(true, chain_index, steps, target_step, capture_lane, capture_out.?, valid, &d0, &d1);
                    } else {
                        self.runChainPacked(false, chain_index, steps, {}, {}, {}, valid, &d0, &d1);
                    }
                    storeValue(&d0, &d1, end);
                }

                inline fn compressPkBlock(pk_states: *[lanes]arch.Packed, pk_buf: *const [lanes][sha256.block_bytes / word_bytes]u32) void {
                    var pk_words: [lanes]arch.BlockWords = undefined;
                    inline for (0..lanes) |lane| {
                        inline for (0..4) |quad| {
                            pk_words[lane][quad] = pk_buf[lane][quad * 4 ..][0..4].*;
                        }
                    }
                    arch.compressStreams(lanes, pk_states, &pk_words);
                }

                /// Runs all len WOTS+ chains (with optional capture) and streams T_len directly
                /// into packed SHA-256 states for category 1 (n == 16), avoiding intermediate
                /// [len]Value transposes and per-block state packing.
                pub fn runPublicKeysSha256(
                    self: *const WotsBatch,
                    comptime len: usize,
                    steps: u32,
                    pk_address: *const T.AddressWords,
                    capture_lengths: ?*const [len]u32,
                    capture_lane: usize,
                    capture_sig: ?*[len][n]u8,
                    valid: usize,
                ) Value {
                    comptime assert(n == 16);
                    comptime assert(T.value_words == 4);
                    const total_data_words = 5 + len * 4;
                    const tail_pos = total_data_words % 16;
                    comptime assert(tail_pos <= 13);
                    const zero_word: Word = @splat(0);
                    assert(@reduce(.And, pk_address[4] == zero_word));
                    assert(@reduce(.And, pk_address[5] == zero_word));

                    var pk_states: [lanes]arch.Packed = @splat(self.midstate);
                    var pk_buf: [lanes][16]u32 = undefined;
                    inline for (0..lanes) |lane| {
                        inline for (0..4) |index| pk_buf[lane][index] = pk_address[index][lane];
                        pk_buf[lane][4] = 0;
                    }
                    var carry: [lanes]u32 = @splat(0);
                    var pos: usize = 5;
                    var d0: [lanes]Vector = undefined;
                    var d1: [lanes]Vector = @splat(@splat(0));

                    if (capture_lengths) |lengths| {
                        const sig = capture_sig.?;
                        for (0..len) |chain_index| {
                            self.runChainPacked(true, @intCast(chain_index), steps, lengths[chain_index], capture_lane, &sig[chain_index], valid, &d0, &d1);
                            inline for (0..4) |j| {
                                inline for (0..lanes) |lane| {
                                    const word = d0[lane][j];
                                    pk_buf[lane][pos] = carry[lane] | (word >> half_bits);
                                    carry[lane] = word << half_bits;
                                }
                                pos += 1;
                                if (pos == 16) {
                                    compressPkBlock(&pk_states, &pk_buf);
                                    pos = 0;
                                }
                            }
                        }
                    } else {
                        for (0..len) |chain_index| {
                            @call(.never_inline, WotsBatch.runChainPacked, .{ self, false, @as(u32, @intCast(chain_index)), steps, {}, {}, {}, valid, &d0, &d1 });
                            inline for (0..4) |j| {
                                inline for (0..lanes) |lane| {
                                    const word = d0[lane][j];
                                    pk_buf[lane][pos] = carry[lane] | (word >> half_bits);
                                    carry[lane] = word << half_bits;
                                }
                                pos += 1;
                                if (pos == 16) {
                                    compressPkBlock(&pk_states, &pk_buf);
                                    pos = 0;
                                }
                            }
                        }
                    }
                    assert(pos == tail_pos);
                    const total_bits: u64 = @as(u64, sha256.block_bytes + 22 + len * n) * 8;
                    inline for (0..lanes) |lane| {
                        pk_buf[lane][tail_pos] = carry[lane] | 0x0000_8000;
                        inline for (tail_pos + 1..14) |index| pk_buf[lane][index] = 0;
                        pk_buf[lane][14] = @truncate(total_bits >> 32);
                        pk_buf[lane][15] = @truncate(total_bits);
                    }
                    compressPkBlock(&pk_states, &pk_buf);
                    inline for (0..lanes) |lane| {
                        d0[lane] = digestLow(pk_states[lane]);
                    }
                    var leaf: Value = undefined;
                    storeValue(&d0, &d1, &leaf);
                    return leaf;
                }

                /// Same as runPublicKeys, returning per-lane digest vectors without transposing into Value.
                pub fn runPublicKeysPacked(
                    self: *const WotsBatch,
                    comptime len: usize,
                    steps: u32,
                    pk_address: *const T.AddressWords,
                    capture_lengths: ?*const [len]u32,
                    capture_lane: usize,
                    capture_sig: ?*[len][n]u8,
                    valid: usize,
                ) [lanes]Vector {
                    comptime assert(n == 16);
                    const total_data_words = 5 + len * 4;
                    const tail_pos = total_data_words % 16;
                    comptime assert(tail_pos <= 13);
                    const zero_word: Word = @splat(0);
                    assert(@reduce(.And, pk_address[4] == zero_word));
                    assert(@reduce(.And, pk_address[5] == zero_word));

                    var pk_states: [lanes]arch.Packed = @splat(self.midstate);
                    var pk_buf: [lanes][16]u32 = undefined;
                    inline for (0..lanes) |lane| {
                        inline for (0..4) |index| pk_buf[lane][index] = pk_address[index][lane];
                        pk_buf[lane][4] = 0;
                    }
                    var carry: [lanes]u32 = @splat(0);
                    var pos: usize = 5;
                    var d0: [lanes]Vector = undefined;
                    var d1: [lanes]Vector = @splat(@splat(0));

                    if (capture_lengths) |lengths| {
                        const sig = capture_sig.?;
                        for (0..len) |chain_index| {
                            self.runChainPacked(true, @intCast(chain_index), steps, lengths[chain_index], capture_lane, &sig[chain_index], valid, &d0, &d1);
                            inline for (0..4) |j| {
                                inline for (0..lanes) |lane| {
                                    const word = d0[lane][j];
                                    pk_buf[lane][pos] = carry[lane] | (word >> half_bits);
                                    carry[lane] = word << half_bits;
                                }
                                pos += 1;
                                if (pos == 16) {
                                    compressPkBlock(&pk_states, &pk_buf);
                                    pos = 0;
                                }
                            }
                        }
                    } else {
                        for (0..len) |chain_index| {
                            @call(.never_inline, WotsBatch.runChainPacked, .{ self, false, @as(u32, @intCast(chain_index)), steps, {}, {}, {}, valid, &d0, &d1 });
                            inline for (0..4) |j| {
                                inline for (0..lanes) |lane| {
                                    const word = d0[lane][j];
                                    pk_buf[lane][pos] = carry[lane] | (word >> half_bits);
                                    carry[lane] = word << half_bits;
                                }
                                pos += 1;
                                if (pos == 16) {
                                    compressPkBlock(&pk_states, &pk_buf);
                                    pos = 0;
                                }
                            }
                        }
                    }
                    assert(pos == tail_pos);
                    const total_bits: u64 = @as(u64, sha256.block_bytes + 22 + len * n) * 8;
                    inline for (0..lanes) |lane| {
                        pk_buf[lane][tail_pos] = carry[lane] | 0x0000_8000;
                        inline for (tail_pos + 1..14) |index| pk_buf[lane][index] = 0;
                        pk_buf[lane][14] = @truncate(total_bits >> 32);
                        pk_buf[lane][15] = @truncate(total_bits);
                    }
                    compressPkBlock(&pk_states, &pk_buf);
                    inline for (0..lanes) |lane| d0[lane] = digestLow(pk_states[lane]);
                    return d0;
                }

                /// Runs all len WOTS+ chains (with optional capture) and streams T_len directly
                /// into SHA-512 (categories 3 and 5: n == 24 or 32), avoiding the [len]Value
                /// intermediate buffer and per-chain transposes.
                pub fn runPublicKeysSha512(
                    self: *const WotsBatch,
                    comptime W: type,
                    comptime len: usize,
                    steps: u32,
                    midstate_sha512: *const sha512.State,
                    pk_address: *const T.AddressWords,
                    capture_lengths: ?*const [len]u32,
                    capture_lane: usize,
                    capture_sig: ?*[len][n]u8,
                    valid: usize,
                ) Value {
                    comptime assert(n == 24 or n == 32);
                    comptime assert(W.lanes == lanes);
                    const total_data_words = 5 + len * T.value_words;
                    const tail_pos = total_data_words % 32;
                    const zero_word: Word = @splat(0);
                    assert(@reduce(.And, pk_address[4] == zero_word));
                    assert(@reduce(.And, pk_address[5] == zero_word));

                    const State512 = if (W.is_streams) [lanes]W.arch.Packed else W.Batch;
                    var pk_state: State512 = if (W.is_streams) @splat(W.arch.pack(midstate_sha512)) else W.Batch.init(midstate_sha512);
                    var pk_buf: [lanes][32]u32 = undefined;
                    inline for (0..lanes) |lane| {
                        inline for (0..4) |index| pk_buf[lane][index] = pk_address[index][lane];
                        pk_buf[lane][4] = 0;
                    }
                    var carry: [lanes]u32 = @splat(0);
                    var pos: usize = 5;
                    var d0: [lanes]Vector = undefined;
                    var d1: [lanes]Vector = @splat(@splat(0));

                    if (capture_lengths) |lengths| {
                        const sig = capture_sig.?;
                        for (0..len) |chain_index| {
                            self.runChainPacked(true, @intCast(chain_index), steps, lengths[chain_index], capture_lane, &sig[chain_index], valid, &d0, &d1);
                            absorbWords512(W, &pk_state, &pk_buf, &carry, &pos, &d0, &d1, valid);
                        }
                    } else {
                        for (0..len) |chain_index| {
                            self.runChainPacked(false, @intCast(chain_index), steps, {}, {}, {}, valid, &d0, &d1);
                            absorbWords512(W, &pk_state, &pk_buf, &carry, &pos, &d0, &d1, valid);
                        }
                    }
                    assert(pos == tail_pos);
                    const total_bits: u64 = @as(u64, sha512.block_bytes + 22 + len * n) * 8;
                    inline for (0..lanes) |lane| {
                        pk_buf[lane][tail_pos] = carry[lane] | 0x0000_8000;
                    }
                    if (comptime tail_pos <= 27) {
                        inline for (0..lanes) |lane| {
                            inline for (tail_pos + 1..30) |index| pk_buf[lane][index] = 0;
                            pk_buf[lane][30] = @truncate(total_bits >> 32);
                            pk_buf[lane][31] = @truncate(total_bits);
                        }
                        compressPkBlock512(W, &pk_state, &pk_buf, valid);
                    } else {
                        inline for (0..lanes) |lane| {
                            inline for (tail_pos + 1..32) |index| pk_buf[lane][index] = 0;
                        }
                        compressPkBlock512(W, &pk_state, &pk_buf, valid);
                        inline for (0..lanes) |lane| {
                            inline for (0..30) |index| pk_buf[lane][index] = 0;
                            pk_buf[lane][30] = @truncate(total_bits >> 32);
                            pk_buf[lane][31] = @truncate(total_bits);
                        }
                        compressPkBlock512(W, &pk_state, &pk_buf, valid);
                    }

                    var leaf: Value = undefined;
                    const wide_out = n / 8;
                    if (comptime W.is_streams) {
                        var unpacked: [lanes]sha512.State = undefined;
                        inline for (0..lanes) |lane| unpacked[lane] = W.arch.unpack(pk_state[lane]);
                        inline for (0..wide_out) |index| {
                            var hi: [lanes]u32 = undefined;
                            var lo: [lanes]u32 = undefined;
                            inline for (0..lanes) |lane| {
                                hi[lane] = @truncate(unpacked[lane][index] >> 32);
                                lo[lane] = @truncate(unpacked[lane][index]);
                            }
                            leaf[2 * index] = hi;
                            leaf[2 * index + 1] = lo;
                        }
                    } else {
                        const states = pk_state.finish(valid);
                        inline for (0..wide_out) |index| {
                            leaf[2 * index] = @truncate(states[index] >> @splat(32));
                            leaf[2 * index + 1] = @truncate(states[index]);
                        }
                    }
                    return leaf;
                }

                /// Same as runPublicKeysSha512 for stream SHA-512 engines, returning per-lane 64-bit digest words directly.
                pub fn runPublicKeysSha512Streams(
                    self: *const WotsBatch,
                    comptime W: type,
                    comptime len: usize,
                    steps: u32,
                    midstate_sha512: *const sha512.State,
                    pk_address: *const T.AddressWords,
                    capture_lengths: ?*const [len]u32,
                    capture_lane: usize,
                    capture_sig: ?*[len][n]u8,
                    valid: usize,
                ) [lanes][n / 8]u64 {
                    comptime assert(W.is_streams);
                    comptime assert(n == 24 or n == 32);
                    comptime assert(W.lanes == lanes);
                    const total_data_words = 5 + len * T.value_words;
                    const tail_pos = total_data_words % 32;
                    const zero_word: Word = @splat(0);
                    assert(@reduce(.And, pk_address[4] == zero_word));
                    assert(@reduce(.And, pk_address[5] == zero_word));

                    var pk_state: [lanes]W.arch.Packed = @splat(W.arch.pack(midstate_sha512));
                    var pk_buf: [lanes][32]u32 = undefined;
                    inline for (0..lanes) |lane| {
                        inline for (0..4) |index| pk_buf[lane][index] = pk_address[index][lane];
                        pk_buf[lane][4] = 0;
                    }
                    var carry: [lanes]u32 = @splat(0);
                    var pos: usize = 5;
                    var d0: [lanes]Vector = undefined;
                    var d1: [lanes]Vector = @splat(@splat(0));

                    if (capture_lengths) |lengths| {
                        const sig = capture_sig.?;
                        for (0..len) |chain_index| {
                            self.runChainPacked(true, @intCast(chain_index), steps, lengths[chain_index], capture_lane, &sig[chain_index], valid, &d0, &d1);
                            absorbWords512(W, &pk_state, &pk_buf, &carry, &pos, &d0, &d1, valid);
                        }
                    } else {
                        for (0..len) |chain_index| {
                            self.runChainPacked(false, @intCast(chain_index), steps, {}, {}, {}, valid, &d0, &d1);
                            absorbWords512(W, &pk_state, &pk_buf, &carry, &pos, &d0, &d1, valid);
                        }
                    }
                    assert(pos == tail_pos);
                    const total_bits: u64 = @as(u64, sha512.block_bytes + 22 + len * n) * 8;
                    inline for (0..lanes) |lane| pk_buf[lane][tail_pos] = carry[lane] | 0x0000_8000;
                    if (comptime tail_pos <= 27) {
                        inline for (0..lanes) |lane| {
                            inline for (tail_pos + 1..30) |index| pk_buf[lane][index] = 0;
                            pk_buf[lane][30] = @truncate(total_bits >> 32);
                            pk_buf[lane][31] = @truncate(total_bits);
                        }
                        compressPkBlock512(W, &pk_state, &pk_buf, valid);
                    } else {
                        inline for (0..lanes) |lane| {
                            inline for (tail_pos + 1..32) |index| pk_buf[lane][index] = 0;
                        }
                        compressPkBlock512(W, &pk_state, &pk_buf, valid);
                        inline for (0..lanes) |lane| {
                            inline for (0..30) |index| pk_buf[lane][index] = 0;
                            pk_buf[lane][30] = @truncate(total_bits >> 32);
                            pk_buf[lane][31] = @truncate(total_bits);
                        }
                        compressPkBlock512(W, &pk_state, &pk_buf, valid);
                    }
                    var out: [lanes][n / 8]u64 = undefined;
                    inline for (0..lanes) |lane| {
                        out[lane][0] = pk_state[lane][0][0];
                        out[lane][1] = pk_state[lane][0][1];
                        out[lane][2] = pk_state[lane][1][0];
                        if (comptime n == 32) out[lane][3] = pk_state[lane][1][1];
                    }
                    return out;
                }

                fn compressPkBlock512(comptime W: type, pk_state: anytype, pk_buf: *const [lanes][32]u32, valid: usize) void {
                    @setEvalBranchQuota(10_000);
                    if (comptime W.is_streams) {
                        var pk_words: [lanes]W.arch.BlockWords = undefined;
                        inline for (0..lanes) |lane| {
                            inline for (0..W.arch.block_vectors) |pair| {
                                const w0 = (@as(u64, pk_buf[lane][4 * pair]) << 32) | pk_buf[lane][4 * pair + 1];
                                const w1 = (@as(u64, pk_buf[lane][4 * pair + 2]) << 32) | pk_buf[lane][4 * pair + 3];
                                pk_words[lane][pair] = .{ w0, w1 };
                            }
                        }
                        W.arch.compressStreamsValid(lanes, pk_state, &pk_words, valid);
                    } else {
                        var words: [sha512.block_words]W.Word = undefined;
                        inline for (0..sha512.block_words) |index| {
                            var wide: [lanes]u64 = undefined;
                            inline for (0..lanes) |lane| {
                                wide[lane] = (@as(u64, pk_buf[lane][2 * index]) << 32) | pk_buf[lane][2 * index + 1];
                            }
                            words[index] = wide;
                        }
                        pk_state.compress(&words, valid);
                    }
                }

                inline fn absorbWords512(
                    comptime W: type,
                    pk_state: anytype,
                    pk_buf: *[lanes][32]u32,
                    carry: *[lanes]u32,
                    pos: *usize,
                    d0: *const [lanes]Vector,
                    d1: *const [lanes]Vector,
                    valid: usize,
                ) void {
                    inline for (0..4) |j| {
                        inline for (0..lanes) |lane| {
                            const word = d0[lane][j];
                            pk_buf[lane][pos.*] = carry[lane] | (word >> half_bits);
                            carry[lane] = word << half_bits;
                        }
                        pos.* += 1;
                        if (pos.* == 32) {
                            compressPkBlock512(W, pk_state, pk_buf, valid);
                            pos.* = 0;
                        }
                    }
                    inline for (0..T.value_words - 4) |j| {
                        inline for (0..lanes) |lane| {
                            const word = d1[lane][j];
                            pk_buf[lane][pos.*] = carry[lane] | (word >> half_bits);
                            carry[lane] = word << half_bits;
                        }
                        pos.* += 1;
                        if (pos.* == 32) {
                            compressPkBlock512(W, pk_state, pk_buf, valid);
                            pos.* = 0;
                        }
                    }
                }
            };

            /// Fused FORS PRF + F leaf generation across an entire FORS subtree: precomputes quad 0
            /// once for FORS_PRF and once for FORS_TREE and keeps secrets in packed registers between PRF and F.
            pub const ForsBatch = struct {
                midstate: arch.Packed,
                prf_w0: Vector,
                leaf_w0: Vector,
                prf_quad0: arch.Packed,
                leaf_quad0: arch.Packed,
                sk_tail: [3]Vector,

                pub fn init(midstate_raw: *const sha256.State, prf_address: *const T.AddressWords, leaf_address: *const T.AddressWords, sk_seed: *const Value) ForsBatch {
                    const midstate = arch.pack(midstate_raw);
                    const prf_w0: Vector = .{ prf_address[0][0], prf_address[1][0], prf_address[2][0], prf_address[3][0] };
                    const leaf_w0: Vector = .{ leaf_address[0][0], leaf_address[1][0], leaf_address[2][0], leaf_address[3][0] };
                    const sk_d0: Vector = .{ sk_seed[0][0], sk_seed[1][0], sk_seed[2][0], sk_seed[3][0] };
                    var sk_d1: Vector = @splat(0);
                    if (has_high) {
                        var hi: [4]u32 = @splat(0);
                        inline for (4..T.value_words) |index| hi[index - 4] = sk_seed[index][0];
                        sk_d1 = hi;
                    }
                    return .{
                        .midstate = midstate,
                        .prf_w0 = prf_w0,
                        .leaf_w0 = leaf_w0,
                        .prf_quad0 = arch.quad0(midstate, prf_w0),
                        .leaf_quad0 = arch.quad0(midstate, leaf_w0),
                        .sk_tail = blockTail(sk_d0, sk_d1),
                    };
                }

                pub fn runLeaves(self: *const ForsBatch, first: u32, valid: usize) Value {
                    assert(valid >= 1 and valid <= lanes);
                    var w4: [lanes]u32 = undefined;
                    var hash_word: [lanes]u32 = undefined;
                    var words: [lanes]arch.BlockWords = undefined;
                    inline for (0..lanes) |lane| {
                        const index = first + @as(u32, @intCast(lane));
                        w4[lane] = index >> half_bits;
                        hash_word[lane] = (index & 0xffff) << half_bits;
                        words[lane] = .{ self.prf_w0, self.sk_tail[0] | Vector{ w4[lane], hash_word[lane], 0, 0 }, self.sk_tail[1], self.sk_tail[2] };
                    }
                    var states: [lanes]arch.Packed = undefined;
                    if (comptime !has_high and @hasDecl(arch, "compressStreamsAfterQuad0UniformAllLowInline")) {
                        arch.compressStreamsAfterQuad0UniformAllLowInline(lanes, self.midstate, self.prf_quad0, &words, &states);
                    } else {
                        arch.compressStreamsAfterQuad0UniformAllInline(lanes, self.midstate, self.prf_quad0, &words, &states);
                    }
                    var d0: [lanes]Vector = undefined;
                    var d1: [lanes]Vector = @splat(@splat(0));
                    inline for (0..lanes) |lane| {
                        d0[lane] = digestLow(states[lane]);
                        if (has_high) d1[lane] = digestHigh(states[lane]);
                    }
                    if (fault.enabled) {
                        const once: [lanes]u32 = @splat(1);
                        injectStreams(.fors_secret, &d0, &d1, &once, 0, valid);
                    }
                    inline for (0..lanes) |lane| {
                        words[lane] = blockWords(self.leaf_w0, w4[lane], d0[lane], d1[lane], hash_word[lane]);
                    }
                    if (comptime !has_high and @hasDecl(arch, "compressStreamsAfterQuad0UniformAllLowInline")) {
                        arch.compressStreamsAfterQuad0UniformAllLowInline(lanes, self.midstate, self.leaf_quad0, &words, &states);
                    } else {
                        arch.compressStreamsAfterQuad0UniformAllInline(lanes, self.midstate, self.leaf_quad0, &words, &states);
                    }
                    inline for (0..lanes) |lane| {
                        d0[lane] = digestLow(states[lane]);
                        if (has_high) d1[lane] = digestHigh(states[lane]);
                    }
                    if (fault.enabled) {
                        const once: [lanes]u32 = @splat(1);
                        injectStreams(.fors_node, &d0, &d1, &once, 0, valid);
                    }
                    var out: Value = undefined;
                    storeValue(&d0, &d1, &out);
                    return out;
                }

                /// Runs lanes FORS leaves into per-lane 128-bit digest vectors (category 1, no Value transpose).
                pub fn runLeavesPacked256(self: *const ForsBatch, first: u32, valid: usize) [lanes]Vector {
                    comptime assert(n == 16);
                    assert(valid >= 1 and valid <= lanes);
                    var w4: [lanes]u32 = undefined;
                    var hash_word: [lanes]u32 = undefined;
                    var words: [lanes]arch.BlockWords = undefined;
                    inline for (0..lanes) |lane| {
                        const index = first + @as(u32, @intCast(lane));
                        w4[lane] = index >> half_bits;
                        hash_word[lane] = (index & 0xffff) << half_bits;
                        words[lane] = .{ self.prf_w0, self.sk_tail[0] | Vector{ w4[lane], hash_word[lane], 0, 0 }, self.sk_tail[1], self.sk_tail[2] };
                    }
                    var states: [lanes]arch.Packed = undefined;
                    if (comptime @hasDecl(arch, "compressStreamsAfterQuad0UniformAllLowValid")) {
                        arch.compressStreamsAfterQuad0UniformAllLowValid(lanes, self.midstate, self.prf_quad0, &words, &states, valid);
                    } else {
                        arch.compressStreamsAfterQuad0UniformAllValid(lanes, self.midstate, self.prf_quad0, &words, &states, valid);
                    }
                    var d0: [lanes]Vector = undefined;
                    var d1: [lanes]Vector = @splat(@splat(0));
                    inline for (0..lanes) |lane| d0[lane] = digestLow(states[lane]);
                    if (fault.enabled) {
                        const once: [lanes]u32 = @splat(1);
                        injectStreams(.fors_secret, &d0, &d1, &once, 0, valid);
                    }
                    inline for (0..lanes) |lane| {
                        words[lane] = blockWords(self.leaf_w0, w4[lane], d0[lane], d1[lane], hash_word[lane]);
                    }
                    if (comptime @hasDecl(arch, "compressStreamsAfterQuad0UniformAllLowValid")) {
                        arch.compressStreamsAfterQuad0UniformAllLowValid(lanes, self.midstate, self.leaf_quad0, &words, &states, valid);
                    } else {
                        arch.compressStreamsAfterQuad0UniformAllValid(lanes, self.midstate, self.leaf_quad0, &words, &states, valid);
                    }
                    inline for (0..lanes) |lane| d0[lane] = digestLow(states[lane]);
                    if (fault.enabled) {
                        const once: [lanes]u32 = @splat(1);
                        injectStreams(.fors_node, &d0, &d1, &once, 0, valid);
                    }
                    return d0;
                }

                /// Runs lanes FORS leaves into per-lane 64-bit node words (categories 3 and 5, no Value transpose).
                pub fn runLeavesPacked512(self: *const ForsBatch, first: u32, valid: usize) [lanes][n / 8]u64 {
                    comptime assert(n == 24 or n == 32);
                    assert(valid >= 1 and valid <= lanes);
                    var w4: [lanes]u32 = undefined;
                    var hash_word: [lanes]u32 = undefined;
                    var words: [lanes]arch.BlockWords = undefined;
                    inline for (0..lanes) |lane| {
                        const index = first + @as(u32, @intCast(lane));
                        w4[lane] = index >> half_bits;
                        hash_word[lane] = (index & 0xffff) << half_bits;
                        words[lane] = .{ self.prf_w0, self.sk_tail[0] | Vector{ w4[lane], hash_word[lane], 0, 0 }, self.sk_tail[1], self.sk_tail[2] };
                    }
                    var states: [lanes]arch.Packed = undefined;
                    arch.compressStreamsAfterQuad0UniformAllValid(lanes, self.midstate, self.prf_quad0, &words, &states, valid);
                    var d0: [lanes]Vector = undefined;
                    var d1: [lanes]Vector = @splat(@splat(0));
                    inline for (0..lanes) |lane| {
                        d0[lane] = digestLow(states[lane]);
                        d1[lane] = digestHigh(states[lane]);
                    }
                    if (fault.enabled) {
                        const once: [lanes]u32 = @splat(1);
                        injectStreams(.fors_secret, &d0, &d1, &once, 0, valid);
                    }
                    inline for (0..lanes) |lane| {
                        words[lane] = blockWords(self.leaf_w0, w4[lane], d0[lane], d1[lane], hash_word[lane]);
                    }
                    arch.compressStreamsAfterQuad0UniformAllValid(lanes, self.midstate, self.leaf_quad0, &words, &states, valid);
                    inline for (0..lanes) |lane| {
                        d0[lane] = digestLow(states[lane]);
                        d1[lane] = digestHigh(states[lane]);
                    }
                    if (fault.enabled) {
                        const once: [lanes]u32 = @splat(1);
                        injectStreams(.fors_node, &d0, &d1, &once, 0, valid);
                    }
                    var out: [lanes][n / 8]u64 = undefined;
                    inline for (0..lanes) |lane| {
                        out[lane][0] = (@as(u64, d0[lane][0]) << 32) | d0[lane][1];
                        out[lane][1] = (@as(u64, d0[lane][2]) << 32) | d0[lane][3];
                        out[lane][2] = (@as(u64, d1[lane][0]) << 32) | d1[lane][1];
                        if (comptime n == 32) out[lane][3] = (@as(u64, d1[lane][2]) << 32) | d1[lane][3];
                    }
                    return out;
                }
            };

            fn injectStreams(comptime point: fault.Point, d0: *[lanes]Vector, d1: *[lanes]Vector, steps_array: *const [lanes]u32, step: u32, valid: usize) void {
                for (0..valid) |lane| {
                    if (step >= steps_array[lane]) continue;
                    var bytes: [n]u8 = undefined;
                    writeDigestBytes(d0[lane], d1[lane], &bytes);
                    fault.inject(point, &bytes);
                    readDigestBytes(&bytes, &d0[lane], &d1[lane]);
                }
            }
        };
    };
}

const testing = std.testing;
const params = @import("../params.zig");
const hash_mod = @import("../hash.zig");
const address_mod = @import("../address.zig");
const wots = @import("../wots.zig");

fn expectChainsMatchScalar(comptime E: type, comptime p: params.Params, random: std.Random) !void {
    const C = Chains(E, p.n);
    const T = tweak.Tweak(E, p.n);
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
    const prefix = engine.RoundsPrefix.init(&context.midstate_sha256, &T.uniformWords(rounds_uniform, &words));
    var starts_array: [C.lanes]u32 = undefined;
    var steps_array: [C.lanes]u32 = undefined;
    var inputs: [C.lanes][p.n]u8 = undefined;
    var value: T.Value = undefined;
    const w = p.w();
    for (0..C.lanes) |lane| {
        starts_array[lane] = random.uintLessThan(u32, w);
        steps_array[lane] = random.uintLessThan(u32, w - starts_array[lane]);
        random.bytes(&inputs[lane]);
        T.setLaneBytes(&value, lane, &inputs[lane]);
    }
    var uniform_value = value;
    C.chainLanes(&prefix, &words, starts_array, steps_array, &value, C.lanes);
    C.chain(&prefix, &words, 1, w - 2, &uniform_value, C.lanes, true);
    for (0..C.lanes) |lane| {
        var lane_address = address;
        lane_address.setKeyPairAddress(key_pair);
        lane_address.setChainAddress(chain_first + @as(u32, @intCast(lane)));
        var expected = inputs[lane];
        wots.Wots(p).chain(&context, &expected, starts_array[lane], steps_array[lane], &lane_address);
        var actual: [p.n]u8 = undefined;
        T.laneBytes(&value, lane, &actual);
        try testing.expectEqualSlices(u8, &expected, &actual);
        expected = inputs[lane];
        wots.Wots(p).chain(&context, &expected, 1, w - 2, &lane_address);
        T.laneBytes(&uniform_value, lane, &actual);
        try testing.expectEqualSlices(u8, &expected, &actual);
    }
}

test "chains of every lane equal the scalar WOTS+ chain" {
    var prng = std.Random.DefaultPrng.init(0x5a256_e020);
    inline for (.{ params.sha2_128s, params.sha2_192s, params.sha2_256s }) |p| {
        for (0..8) |_| {
            try expectChainsMatchScalar(engine.Transposed(8), p, prng.random());
            try expectChainsMatchScalar(engine.Transposed(32), p, prng.random());
            if (sha256.x86.compiles and sha256.x86.detect()) try expectChainsMatchScalar(engine.Streams(sha256.x86, 8), p, prng.random());
            if (sha256.x86.compiles and sha256.x86.detect()) try expectChainsMatchScalar(engine.Streams(sha256.x86, 4), p, prng.random());
            if (sha256.aarch64.compiles and sha256.aarch64.detect()) try expectChainsMatchScalar(engine.Streams(sha256.aarch64, 8), p, prng.random());
        }
    }
}
