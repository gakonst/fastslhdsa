// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity ^0.8.24;

import {PreHash} from "./PreHash.sol";

/// @title SLHDSACore
/// @notice Gas-optimised SLH-DSA verification (FIPS 205) for the SHA-2
/// parameter sets, shared by the per-set libraries (SLHDSA_SHA2_128s and so on),
/// which pass their parameters as one packed word (see PARAMS in each).
///
/// Design: the signature is read from calldata where it lies (any offset, no
/// copy); every tweakable hash input lives in one fixed buffer,
/// PK.seed || zeros || ADRSc || message, whose 22-byte compressed address is
/// rewritten with one mstore per hash and whose message slots receive the
/// SHA-256 precompile's output directly. F always uses the precompile; H, T
/// and H_msg use it for n = 16 and a SHA-512 written in Yul, started from the
/// midstate of the PK.seed block, for n = 24 and 32.
///
/// Precompile results: every staticcall to the SHA-256 precompile forwards
/// all but 1/64 of the remaining gas, so a call can fail only by running out
/// of gas, and then leaves the frame at most cost / 63 + 1 gas: less than
/// whatever verification work follows any call (at least an mload, compare
/// and return after the last one). A failed call therefore always ends in an
/// out-of-gas revert, never in a result, and hot loops pop the success flag
/// (test_gasLimitSweep checks this at many gas limits).
///
/// Malformed input never reverts: a public key or signature of the wrong
/// length, a context longer than 255 bytes, an unknown pre-hash function or a
/// digest of the wrong length makes verification return false.
library SLHDSACore {
    uint256 internal constant CONTEXT_BYTES_MAX = 255;

    /// Layout of the packed parameter word.
    uint256 internal constant SHIFT_H_PRIME = 8;
    uint256 internal constant SHIFT_D = 16;
    uint256 internal constant SHIFT_A = 24;
    uint256 internal constant SHIFT_K = 32;
    uint256 internal constant SHIFT_M = 40;
    uint256 internal constant SHIFT_SIGNATURE_BYTES = 48;

    /// Scratch memory, relative to its base. The hash buffer holds
    /// PK.seed || zeros at 0..64, ADRSc at 64..86 (written by an mstore at 54)
    /// and two n-byte node slots from 86; T inputs use the same shape with
    /// up to len n-byte slots.
    uint256 private constant HASH_BUFFER = 0;
    uint256 private constant T_BUFFER = 256;
    uint256 private constant DIGEST = 2816;
    uint256 private constant NODE = 2880;
    uint256 private constant MIDSTATE = 2944;
    uint256 private constant SCHEDULE = 3008;
    uint256 private constant SCRATCH_BYTES = 3520;
    /// SHA-512 initial hash value (FIPS 180-4 5.3.5) as (a, b, c, d), (e, f, g, h).
    uint256 private constant SHA512_IV_ABCD = 0x6a09e667f3bcc908bb67ae8584caa73b3c6ef372fe94f82ba54ff53a5f1d36f1;
    uint256 private constant SHA512_IV_EFGH = 0x510e527fade682d19b05688c2b3e6c1f1f83d9abfb41bd6b5be0cd19137e2179;
    /// Room after R || PK.seed || PK.root || M' for SHA-512 padding and MGF1.
    uint256 private constant MESSAGE_SLACK_BYTES = 256;

    // ---------------------------------------------------------------- entry points

    /// slh_verify (algorithm 24).
    function verify(
        uint256 params,
        bytes calldata publicKey,
        bytes calldata message,
        bytes calldata context,
        bytes calldata signature
    ) internal view returns (bool) {
        if (!lengthsValid(params, publicKey, signature)) return false;
        if (context.length > CONTEXT_BYTES_MAX) return false;
        uint256 mPrimeBytes = 2 + context.length + message.length;
        uint256 mPrime = allocateMessage(params, mPrimeBytes);
        assembly ("memory-safe") {
            mstore(mPrime, shl(240, context.length))
            calldatacopy(add(mPrime, 2), context.offset, context.length)
            calldatacopy(add(add(mPrime, 2), context.length), message.offset, message.length)
        }
        return verifyMessage(params, publicKey, signature, mPrime, mPrimeBytes);
    }

    /// slh_verify with the message in memory (for messages built on chain,
    /// such as a digest), the other arguments in calldata.
    function verifyMemory(
        uint256 params,
        bytes calldata publicKey,
        bytes memory message,
        bytes calldata context,
        bytes calldata signature
    ) internal view returns (bool) {
        if (!lengthsValid(params, publicKey, signature)) return false;
        if (context.length > CONTEXT_BYTES_MAX) return false;
        uint256 mPrimeBytes = 2 + context.length + message.length;
        uint256 mPrime = allocateMessage(params, mPrimeBytes);
        assembly ("memory-safe") {
            mstore(mPrime, shl(240, context.length))
            calldatacopy(add(mPrime, 2), context.offset, context.length)
            mcopy(add(add(mPrime, 2), context.length), add(message, 32), mload(message))
        }
        return verifyMessage(params, publicKey, signature, mPrime, mPrimeBytes);
    }

    /// hash_slh_verify (algorithm 25) with PH(M) = digest computed by the caller
    /// with the function preHash (an identifier of PreHash).
    function verifyPrehashed(
        uint256 params,
        bytes calldata publicKey,
        uint8 preHash,
        bytes calldata digest,
        bytes calldata context,
        bytes calldata signature
    ) internal view returns (bool) {
        if (!lengthsValid(params, publicKey, signature)) return false;
        if (context.length > CONTEXT_BYTES_MAX) return false;
        uint256 digestBytes = PreHash.digestBytes(preHash);
        if (digestBytes == 0) return false;
        if (digest.length != digestBytes) return false;
        uint256 mPrimeBytes = 2 + context.length + PreHash.OID_BYTES + digestBytes;
        uint256 mPrime = allocateMessage(params, mPrimeBytes);
        bytes11 oid = PreHash.oid(preHash);
        assembly ("memory-safe") {
            mstore(mPrime, or(shl(248, 1), shl(240, context.length)))
            calldatacopy(add(mPrime, 2), context.offset, context.length)
            let oidAt := add(add(mPrime, 2), context.length)
            mstore(oidAt, oid)
            calldatacopy(add(oidAt, 11), digest.offset, digest.length)
        }
        return verifyMessage(params, publicKey, signature, mPrime, mPrimeBytes);
    }

    /// hash_slh_verify (algorithm 25) with PH = SHA-256 computed here.
    function verifyPrehashSha256(
        uint256 params,
        bytes calldata publicKey,
        bytes calldata message,
        bytes calldata context,
        bytes calldata signature
    ) internal view returns (bool) {
        if (!lengthsValid(params, publicKey, signature)) return false;
        if (context.length > CONTEXT_BYTES_MAX) return false;
        bytes32 digest = sha256(message);
        uint256 mPrimeBytes = 2 + context.length + PreHash.OID_BYTES + 32;
        uint256 mPrime = allocateMessage(params, mPrimeBytes);
        bytes11 oid = PreHash.oid(PreHash.SHA2_256);
        assembly ("memory-safe") {
            mstore(mPrime, or(shl(248, 1), shl(240, context.length)))
            calldatacopy(add(mPrime, 2), context.offset, context.length)
            let oidAt := add(add(mPrime, 2), context.length)
            mstore(oidAt, oid)
            mstore(add(oidAt, 11), digest)
        }
        return verifyMessage(params, publicKey, signature, mPrime, mPrimeBytes);
    }

    /// slh_verify_internal (algorithm 20) on a caller-formatted M'.
    function verifyInternal(
        uint256 params,
        bytes calldata publicKey,
        bytes calldata mPrimeInput,
        bytes calldata signature
    ) internal view returns (bool) {
        if (!lengthsValid(params, publicKey, signature)) return false;
        uint256 mPrime = allocateMessage(params, mPrimeInput.length);
        assembly ("memory-safe") {
            calldatacopy(mPrime, mPrimeInput.offset, mPrimeInput.length)
        }
        return verifyMessage(params, publicKey, signature, mPrime, mPrimeInput.length);
    }

    function lengthsValid(uint256 params, bytes calldata publicKey, bytes calldata signature)
        internal
        pure
        returns (bool)
    {
        uint256 n = params & 0xff;
        if (publicKey.length != 2 * n) return false;
        return signature.length == (params >> SHIFT_SIGNATURE_BYTES) & 0xffff;
    }

    /// Allocates R || PK.seed || PK.root || M' with slack and returns where M' goes.
    function allocateMessage(uint256 params, uint256 mPrimeBytes) private pure returns (uint256 mPrime) {
        uint256 n = params & 0xff;
        assembly ("memory-safe") {
            let start := mload(0x40)
            mPrime := add(start, mul(3, n))
            mstore(0x40, and(add(add(mPrime, mPrimeBytes), add(MESSAGE_SLACK_BYTES, 31)), not(31)))
        }
    }

    // ---------------------------------------------------------------- algorithm 20

    function verifyMessage(
        uint256 params,
        bytes calldata publicKey,
        bytes calldata signature,
        uint256 mPrime,
        uint256 mPrimeBytes
    ) private view returns (bool valid) {
        assembly ("memory-safe") {
            // ------------------------------------------------ SHA-512 (FIPS 180-4)
            // State as two packed words (a, b, c, d) and (e, f, g, h) at call
            // boundaries; sha512Rounds keeps the eight lanes unpacked in Yul
            // variables rotated at generation time, with a 16-word circular
            // schedule W in scratch memory.

            function sha512Block(abcd0, efgh0, blockPtr, w) -> abcd, efgh {
                abcd, efgh := sha512Rounds(abcd0, efgh0, blockPtr, w)
                let high := 0x8000000000000000800000000000000080000000000000008000000000000000
                abcd := xor(add(and(abcd, not(high)), and(abcd0, not(high))), and(xor(abcd, abcd0), high))
                efgh := xor(add(and(efgh, not(high)), and(efgh0, not(high))), and(xor(efgh, efgh0), high))
            }

            /// The 80 rounds with W expanded inline in a 16-word circular buffer.
            /// A 64-bit value x doubled to x | x << 64 rotates right by r as its
            /// low 64 bits after a shift right by r.
            function sha512Rounds(abcd0, efgh0, blockPtr, w) -> abcd, efgh {
                // generated: sha512 rounds (script/sha512_rounds.py)
                let s3 := and(abcd0, 0xffffffffffffffff)
                let s2 := shr(192, shl(128, abcd0))
                abcd := shr(192, shl(64, abcd0))
                abcd0 := shr(192, abcd0)
                let s7 := and(efgh0, 0xffffffffffffffff)
                let s6 := shr(192, shl(128, efgh0))
                efgh := shr(192, shl(64, efgh0))
                efgh0 := shr(192, efgh0)
                {
                    let blk := mload(add(blockPtr, 0))
                    {
                        {
                            let wt := shr(192, blk)
                            mstore(add(w, 0), wt)
                            let ee := or(efgh0, shl(64, efgh0))
                            s7 := add(
                                add(s7, xor(s6, and(efgh0, xor(efgh, s6)))),
                                add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x428a2f98d728ae22, wt))
                            )
                        }
                        s3 := and(add(s3, s7), 0xffffffffffffffff)
                        {
                            let aa := or(abcd0, shl(64, abcd0))
                            s7 := and(
                                add(
                                    add(s7, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                    or(and(abcd0, abcd), and(s2, or(abcd0, abcd)))
                                ),
                                0xffffffffffffffff
                            )
                        }
                    }
                    {
                        {
                            let wt := shr(192, shl(64, blk))
                            mstore(add(w, 32), wt)
                            let ee := or(s3, shl(64, s3))
                            s6 := add(
                                add(s6, xor(efgh, and(s3, xor(efgh0, efgh)))),
                                add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x7137449123ef65cd, wt))
                            )
                        }
                        s2 := and(add(s2, s6), 0xffffffffffffffff)
                        {
                            let aa := or(s7, shl(64, s7))
                            s6 := and(
                                add(
                                    add(s6, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                    or(and(s7, abcd0), and(abcd, or(s7, abcd0)))
                                ),
                                0xffffffffffffffff
                            )
                        }
                    }
                    {
                        {
                            let wt := shr(192, shl(128, blk))
                            mstore(add(w, 64), wt)
                            let ee := or(s2, shl(64, s2))
                            efgh := add(
                                add(efgh, xor(efgh0, and(s2, xor(s3, efgh0)))),
                                add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0xb5c0fbcfec4d3b2f, wt))
                            )
                        }
                        abcd := and(add(abcd, efgh), 0xffffffffffffffff)
                        {
                            let aa := or(s6, shl(64, s6))
                            efgh := and(
                                add(
                                    add(efgh, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                    or(and(s6, s7), and(abcd0, or(s6, s7)))
                                ),
                                0xffffffffffffffff
                            )
                        }
                    }
                    {
                        {
                            let wt := and(blk, 0xffffffffffffffff)
                            mstore(add(w, 96), wt)
                            let ee := or(abcd, shl(64, abcd))
                            efgh0 := add(
                                add(efgh0, xor(s3, and(abcd, xor(s2, s3)))),
                                add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0xe9b5dba58189dbbc, wt))
                            )
                        }
                        abcd0 := and(add(abcd0, efgh0), 0xffffffffffffffff)
                        {
                            let aa := or(efgh, shl(64, efgh))
                            efgh0 := and(
                                add(
                                    add(efgh0, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                    or(and(efgh, s6), and(s7, or(efgh, s6)))
                                ),
                                0xffffffffffffffff
                            )
                        }
                    }
                }
                {
                    let blk := mload(add(blockPtr, 32))
                    {
                        {
                            let wt := shr(192, blk)
                            mstore(add(w, 128), wt)
                            let ee := or(abcd0, shl(64, abcd0))
                            s3 := add(
                                add(s3, xor(s2, and(abcd0, xor(abcd, s2)))),
                                add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x3956c25bf348b538, wt))
                            )
                        }
                        s7 := and(add(s7, s3), 0xffffffffffffffff)
                        {
                            let aa := or(efgh0, shl(64, efgh0))
                            s3 := and(
                                add(
                                    add(s3, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                    or(and(efgh0, efgh), and(s6, or(efgh0, efgh)))
                                ),
                                0xffffffffffffffff
                            )
                        }
                    }
                    {
                        {
                            let wt := shr(192, shl(64, blk))
                            mstore(add(w, 160), wt)
                            let ee := or(s7, shl(64, s7))
                            s2 := add(
                                add(s2, xor(abcd, and(s7, xor(abcd0, abcd)))),
                                add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x59f111f1b605d019, wt))
                            )
                        }
                        s6 := and(add(s6, s2), 0xffffffffffffffff)
                        {
                            let aa := or(s3, shl(64, s3))
                            s2 := and(
                                add(
                                    add(s2, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                    or(and(s3, efgh0), and(efgh, or(s3, efgh0)))
                                ),
                                0xffffffffffffffff
                            )
                        }
                    }
                    {
                        {
                            let wt := shr(192, shl(128, blk))
                            mstore(add(w, 192), wt)
                            let ee := or(s6, shl(64, s6))
                            abcd := add(
                                add(abcd, xor(abcd0, and(s6, xor(s7, abcd0)))),
                                add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x923f82a4af194f9b, wt))
                            )
                        }
                        efgh := and(add(efgh, abcd), 0xffffffffffffffff)
                        {
                            let aa := or(s2, shl(64, s2))
                            abcd := and(
                                add(
                                    add(abcd, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                    or(and(s2, s3), and(efgh0, or(s2, s3)))
                                ),
                                0xffffffffffffffff
                            )
                        }
                    }
                    {
                        {
                            let wt := and(blk, 0xffffffffffffffff)
                            mstore(add(w, 224), wt)
                            let ee := or(efgh, shl(64, efgh))
                            abcd0 := add(
                                add(abcd0, xor(s7, and(efgh, xor(s6, s7)))),
                                add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0xab1c5ed5da6d8118, wt))
                            )
                        }
                        efgh0 := and(add(efgh0, abcd0), 0xffffffffffffffff)
                        {
                            let aa := or(abcd, shl(64, abcd))
                            abcd0 := and(
                                add(
                                    add(abcd0, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                    or(and(abcd, s2), and(s3, or(abcd, s2)))
                                ),
                                0xffffffffffffffff
                            )
                        }
                    }
                }
                {
                    let blk := mload(add(blockPtr, 64))
                    {
                        {
                            let wt := shr(192, blk)
                            mstore(add(w, 256), wt)
                            let ee := or(efgh0, shl(64, efgh0))
                            s7 := add(
                                add(s7, xor(s6, and(efgh0, xor(efgh, s6)))),
                                add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0xd807aa98a3030242, wt))
                            )
                        }
                        s3 := and(add(s3, s7), 0xffffffffffffffff)
                        {
                            let aa := or(abcd0, shl(64, abcd0))
                            s7 := and(
                                add(
                                    add(s7, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                    or(and(abcd0, abcd), and(s2, or(abcd0, abcd)))
                                ),
                                0xffffffffffffffff
                            )
                        }
                    }
                    {
                        {
                            let wt := shr(192, shl(64, blk))
                            mstore(add(w, 288), wt)
                            let ee := or(s3, shl(64, s3))
                            s6 := add(
                                add(s6, xor(efgh, and(s3, xor(efgh0, efgh)))),
                                add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x12835b0145706fbe, wt))
                            )
                        }
                        s2 := and(add(s2, s6), 0xffffffffffffffff)
                        {
                            let aa := or(s7, shl(64, s7))
                            s6 := and(
                                add(
                                    add(s6, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                    or(and(s7, abcd0), and(abcd, or(s7, abcd0)))
                                ),
                                0xffffffffffffffff
                            )
                        }
                    }
                    {
                        {
                            let wt := shr(192, shl(128, blk))
                            mstore(add(w, 320), wt)
                            let ee := or(s2, shl(64, s2))
                            efgh := add(
                                add(efgh, xor(efgh0, and(s2, xor(s3, efgh0)))),
                                add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x243185be4ee4b28c, wt))
                            )
                        }
                        abcd := and(add(abcd, efgh), 0xffffffffffffffff)
                        {
                            let aa := or(s6, shl(64, s6))
                            efgh := and(
                                add(
                                    add(efgh, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                    or(and(s6, s7), and(abcd0, or(s6, s7)))
                                ),
                                0xffffffffffffffff
                            )
                        }
                    }
                    {
                        {
                            let wt := and(blk, 0xffffffffffffffff)
                            mstore(add(w, 352), wt)
                            let ee := or(abcd, shl(64, abcd))
                            efgh0 := add(
                                add(efgh0, xor(s3, and(abcd, xor(s2, s3)))),
                                add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x550c7dc3d5ffb4e2, wt))
                            )
                        }
                        abcd0 := and(add(abcd0, efgh0), 0xffffffffffffffff)
                        {
                            let aa := or(efgh, shl(64, efgh))
                            efgh0 := and(
                                add(
                                    add(efgh0, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                    or(and(efgh, s6), and(s7, or(efgh, s6)))
                                ),
                                0xffffffffffffffff
                            )
                        }
                    }
                }
                {
                    let blk := mload(add(blockPtr, 96))
                    {
                        {
                            let wt := shr(192, blk)
                            mstore(add(w, 384), wt)
                            let ee := or(abcd0, shl(64, abcd0))
                            s3 := add(
                                add(s3, xor(s2, and(abcd0, xor(abcd, s2)))),
                                add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x72be5d74f27b896f, wt))
                            )
                        }
                        s7 := and(add(s7, s3), 0xffffffffffffffff)
                        {
                            let aa := or(efgh0, shl(64, efgh0))
                            s3 := and(
                                add(
                                    add(s3, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                    or(and(efgh0, efgh), and(s6, or(efgh0, efgh)))
                                ),
                                0xffffffffffffffff
                            )
                        }
                    }
                    {
                        {
                            let wt := shr(192, shl(64, blk))
                            mstore(add(w, 416), wt)
                            let ee := or(s7, shl(64, s7))
                            s2 := add(
                                add(s2, xor(abcd, and(s7, xor(abcd0, abcd)))),
                                add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x80deb1fe3b1696b1, wt))
                            )
                        }
                        s6 := and(add(s6, s2), 0xffffffffffffffff)
                        {
                            let aa := or(s3, shl(64, s3))
                            s2 := and(
                                add(
                                    add(s2, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                    or(and(s3, efgh0), and(efgh, or(s3, efgh0)))
                                ),
                                0xffffffffffffffff
                            )
                        }
                    }
                    {
                        {
                            let wt := shr(192, shl(128, blk))
                            mstore(add(w, 448), wt)
                            let ee := or(s6, shl(64, s6))
                            abcd := add(
                                add(abcd, xor(abcd0, and(s6, xor(s7, abcd0)))),
                                add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x9bdc06a725c71235, wt))
                            )
                        }
                        efgh := and(add(efgh, abcd), 0xffffffffffffffff)
                        {
                            let aa := or(s2, shl(64, s2))
                            abcd := and(
                                add(
                                    add(abcd, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                    or(and(s2, s3), and(efgh0, or(s2, s3)))
                                ),
                                0xffffffffffffffff
                            )
                        }
                    }
                    {
                        {
                            let wt := and(blk, 0xffffffffffffffff)
                            mstore(add(w, 480), wt)
                            let ee := or(efgh, shl(64, efgh))
                            abcd0 := add(
                                add(abcd0, xor(s7, and(efgh, xor(s6, s7)))),
                                add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0xc19bf174cf692694, wt))
                            )
                        }
                        efgh0 := and(add(efgh0, abcd0), 0xffffffffffffffff)
                        {
                            let aa := or(abcd, shl(64, abcd))
                            abcd0 := and(
                                add(
                                    add(abcd0, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                    or(and(abcd, s2), and(s3, or(abcd, s2)))
                                ),
                                0xffffffffffffffff
                            )
                        }
                    }
                }
                {
                    {
                        let x := mload(add(w, 448))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 288)))
                        let y := mload(add(w, 32))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 0)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(efgh0, shl(64, efgh0))
                        s7 := add(
                            add(s7, xor(s6, and(efgh0, xor(efgh, s6)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0xe49b69c19ef14ad2, wt))
                        )
                    }
                    s3 := and(add(s3, s7), 0xffffffffffffffff)
                    {
                        let aa := or(abcd0, shl(64, abcd0))
                        s7 := and(
                            add(
                                add(s7, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(abcd0, abcd), and(s2, or(abcd0, abcd)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 480))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 320)))
                        let y := mload(add(w, 64))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 32)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s3, shl(64, s3))
                        s6 := add(
                            add(s6, xor(efgh, and(s3, xor(efgh0, efgh)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0xefbe4786384f25e3, wt))
                        )
                    }
                    s2 := and(add(s2, s6), 0xffffffffffffffff)
                    {
                        let aa := or(s7, shl(64, s7))
                        s6 := and(
                            add(
                                add(s6, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s7, abcd0), and(abcd, or(s7, abcd0)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 0))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 352)))
                        let y := mload(add(w, 96))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 64)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s2, shl(64, s2))
                        efgh := add(
                            add(efgh, xor(efgh0, and(s2, xor(s3, efgh0)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x0fc19dc68b8cd5b5, wt))
                        )
                    }
                    abcd := and(add(abcd, efgh), 0xffffffffffffffff)
                    {
                        let aa := or(s6, shl(64, s6))
                        efgh := and(
                            add(
                                add(efgh, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s6, s7), and(abcd0, or(s6, s7)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 32))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 384)))
                        let y := mload(add(w, 128))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 96)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(abcd, shl(64, abcd))
                        efgh0 := add(
                            add(efgh0, xor(s3, and(abcd, xor(s2, s3)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x240ca1cc77ac9c65, wt))
                        )
                    }
                    abcd0 := and(add(abcd0, efgh0), 0xffffffffffffffff)
                    {
                        let aa := or(efgh, shl(64, efgh))
                        efgh0 := and(
                            add(
                                add(efgh0, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(efgh, s6), and(s7, or(efgh, s6)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 64))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 416)))
                        let y := mload(add(w, 160))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 128)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(abcd0, shl(64, abcd0))
                        s3 := add(
                            add(s3, xor(s2, and(abcd0, xor(abcd, s2)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x2de92c6f592b0275, wt))
                        )
                    }
                    s7 := and(add(s7, s3), 0xffffffffffffffff)
                    {
                        let aa := or(efgh0, shl(64, efgh0))
                        s3 := and(
                            add(
                                add(s3, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(efgh0, efgh), and(s6, or(efgh0, efgh)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 96))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 448)))
                        let y := mload(add(w, 192))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 160)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s7, shl(64, s7))
                        s2 := add(
                            add(s2, xor(abcd, and(s7, xor(abcd0, abcd)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x4a7484aa6ea6e483, wt))
                        )
                    }
                    s6 := and(add(s6, s2), 0xffffffffffffffff)
                    {
                        let aa := or(s3, shl(64, s3))
                        s2 := and(
                            add(
                                add(s2, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s3, efgh0), and(efgh, or(s3, efgh0)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 128))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 480)))
                        let y := mload(add(w, 224))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 192)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s6, shl(64, s6))
                        abcd := add(
                            add(abcd, xor(abcd0, and(s6, xor(s7, abcd0)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x5cb0a9dcbd41fbd4, wt))
                        )
                    }
                    efgh := and(add(efgh, abcd), 0xffffffffffffffff)
                    {
                        let aa := or(s2, shl(64, s2))
                        abcd := and(
                            add(
                                add(abcd, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s2, s3), and(efgh0, or(s2, s3)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 160))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 0)))
                        let y := mload(add(w, 256))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 224)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(efgh, shl(64, efgh))
                        abcd0 := add(
                            add(abcd0, xor(s7, and(efgh, xor(s6, s7)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x76f988da831153b5, wt))
                        )
                    }
                    efgh0 := and(add(efgh0, abcd0), 0xffffffffffffffff)
                    {
                        let aa := or(abcd, shl(64, abcd))
                        abcd0 := and(
                            add(
                                add(abcd0, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(abcd, s2), and(s3, or(abcd, s2)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 192))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 32)))
                        let y := mload(add(w, 288))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 256)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(efgh0, shl(64, efgh0))
                        s7 := add(
                            add(s7, xor(s6, and(efgh0, xor(efgh, s6)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x983e5152ee66dfab, wt))
                        )
                    }
                    s3 := and(add(s3, s7), 0xffffffffffffffff)
                    {
                        let aa := or(abcd0, shl(64, abcd0))
                        s7 := and(
                            add(
                                add(s7, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(abcd0, abcd), and(s2, or(abcd0, abcd)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 224))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 64)))
                        let y := mload(add(w, 320))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 288)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s3, shl(64, s3))
                        s6 := add(
                            add(s6, xor(efgh, and(s3, xor(efgh0, efgh)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0xa831c66d2db43210, wt))
                        )
                    }
                    s2 := and(add(s2, s6), 0xffffffffffffffff)
                    {
                        let aa := or(s7, shl(64, s7))
                        s6 := and(
                            add(
                                add(s6, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s7, abcd0), and(abcd, or(s7, abcd0)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 256))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 96)))
                        let y := mload(add(w, 352))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 320)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s2, shl(64, s2))
                        efgh := add(
                            add(efgh, xor(efgh0, and(s2, xor(s3, efgh0)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0xb00327c898fb213f, wt))
                        )
                    }
                    abcd := and(add(abcd, efgh), 0xffffffffffffffff)
                    {
                        let aa := or(s6, shl(64, s6))
                        efgh := and(
                            add(
                                add(efgh, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s6, s7), and(abcd0, or(s6, s7)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 288))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 128)))
                        let y := mload(add(w, 384))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 352)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(abcd, shl(64, abcd))
                        efgh0 := add(
                            add(efgh0, xor(s3, and(abcd, xor(s2, s3)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0xbf597fc7beef0ee4, wt))
                        )
                    }
                    abcd0 := and(add(abcd0, efgh0), 0xffffffffffffffff)
                    {
                        let aa := or(efgh, shl(64, efgh))
                        efgh0 := and(
                            add(
                                add(efgh0, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(efgh, s6), and(s7, or(efgh, s6)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 320))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 160)))
                        let y := mload(add(w, 416))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 384)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(abcd0, shl(64, abcd0))
                        s3 := add(
                            add(s3, xor(s2, and(abcd0, xor(abcd, s2)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0xc6e00bf33da88fc2, wt))
                        )
                    }
                    s7 := and(add(s7, s3), 0xffffffffffffffff)
                    {
                        let aa := or(efgh0, shl(64, efgh0))
                        s3 := and(
                            add(
                                add(s3, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(efgh0, efgh), and(s6, or(efgh0, efgh)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 352))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 192)))
                        let y := mload(add(w, 448))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 416)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s7, shl(64, s7))
                        s2 := add(
                            add(s2, xor(abcd, and(s7, xor(abcd0, abcd)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0xd5a79147930aa725, wt))
                        )
                    }
                    s6 := and(add(s6, s2), 0xffffffffffffffff)
                    {
                        let aa := or(s3, shl(64, s3))
                        s2 := and(
                            add(
                                add(s2, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s3, efgh0), and(efgh, or(s3, efgh0)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 384))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 224)))
                        let y := mload(add(w, 480))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 448)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s6, shl(64, s6))
                        abcd := add(
                            add(abcd, xor(abcd0, and(s6, xor(s7, abcd0)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x06ca6351e003826f, wt))
                        )
                    }
                    efgh := and(add(efgh, abcd), 0xffffffffffffffff)
                    {
                        let aa := or(s2, shl(64, s2))
                        abcd := and(
                            add(
                                add(abcd, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s2, s3), and(efgh0, or(s2, s3)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 416))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 256)))
                        let y := mload(add(w, 0))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 480)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(efgh, shl(64, efgh))
                        abcd0 := add(
                            add(abcd0, xor(s7, and(efgh, xor(s6, s7)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x142929670a0e6e70, wt))
                        )
                    }
                    efgh0 := and(add(efgh0, abcd0), 0xffffffffffffffff)
                    {
                        let aa := or(abcd, shl(64, abcd))
                        abcd0 := and(
                            add(
                                add(abcd0, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(abcd, s2), and(s3, or(abcd, s2)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 448))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 288)))
                        let y := mload(add(w, 32))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 0)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(efgh0, shl(64, efgh0))
                        s7 := add(
                            add(s7, xor(s6, and(efgh0, xor(efgh, s6)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x27b70a8546d22ffc, wt))
                        )
                    }
                    s3 := and(add(s3, s7), 0xffffffffffffffff)
                    {
                        let aa := or(abcd0, shl(64, abcd0))
                        s7 := and(
                            add(
                                add(s7, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(abcd0, abcd), and(s2, or(abcd0, abcd)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 480))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 320)))
                        let y := mload(add(w, 64))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 32)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s3, shl(64, s3))
                        s6 := add(
                            add(s6, xor(efgh, and(s3, xor(efgh0, efgh)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x2e1b21385c26c926, wt))
                        )
                    }
                    s2 := and(add(s2, s6), 0xffffffffffffffff)
                    {
                        let aa := or(s7, shl(64, s7))
                        s6 := and(
                            add(
                                add(s6, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s7, abcd0), and(abcd, or(s7, abcd0)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 0))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 352)))
                        let y := mload(add(w, 96))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 64)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s2, shl(64, s2))
                        efgh := add(
                            add(efgh, xor(efgh0, and(s2, xor(s3, efgh0)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x4d2c6dfc5ac42aed, wt))
                        )
                    }
                    abcd := and(add(abcd, efgh), 0xffffffffffffffff)
                    {
                        let aa := or(s6, shl(64, s6))
                        efgh := and(
                            add(
                                add(efgh, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s6, s7), and(abcd0, or(s6, s7)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 32))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 384)))
                        let y := mload(add(w, 128))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 96)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(abcd, shl(64, abcd))
                        efgh0 := add(
                            add(efgh0, xor(s3, and(abcd, xor(s2, s3)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x53380d139d95b3df, wt))
                        )
                    }
                    abcd0 := and(add(abcd0, efgh0), 0xffffffffffffffff)
                    {
                        let aa := or(efgh, shl(64, efgh))
                        efgh0 := and(
                            add(
                                add(efgh0, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(efgh, s6), and(s7, or(efgh, s6)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 64))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 416)))
                        let y := mload(add(w, 160))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 128)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(abcd0, shl(64, abcd0))
                        s3 := add(
                            add(s3, xor(s2, and(abcd0, xor(abcd, s2)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x650a73548baf63de, wt))
                        )
                    }
                    s7 := and(add(s7, s3), 0xffffffffffffffff)
                    {
                        let aa := or(efgh0, shl(64, efgh0))
                        s3 := and(
                            add(
                                add(s3, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(efgh0, efgh), and(s6, or(efgh0, efgh)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 96))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 448)))
                        let y := mload(add(w, 192))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 160)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s7, shl(64, s7))
                        s2 := add(
                            add(s2, xor(abcd, and(s7, xor(abcd0, abcd)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x766a0abb3c77b2a8, wt))
                        )
                    }
                    s6 := and(add(s6, s2), 0xffffffffffffffff)
                    {
                        let aa := or(s3, shl(64, s3))
                        s2 := and(
                            add(
                                add(s2, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s3, efgh0), and(efgh, or(s3, efgh0)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 128))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 480)))
                        let y := mload(add(w, 224))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 192)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s6, shl(64, s6))
                        abcd := add(
                            add(abcd, xor(abcd0, and(s6, xor(s7, abcd0)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x81c2c92e47edaee6, wt))
                        )
                    }
                    efgh := and(add(efgh, abcd), 0xffffffffffffffff)
                    {
                        let aa := or(s2, shl(64, s2))
                        abcd := and(
                            add(
                                add(abcd, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s2, s3), and(efgh0, or(s2, s3)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 160))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 0)))
                        let y := mload(add(w, 256))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 224)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(efgh, shl(64, efgh))
                        abcd0 := add(
                            add(abcd0, xor(s7, and(efgh, xor(s6, s7)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x92722c851482353b, wt))
                        )
                    }
                    efgh0 := and(add(efgh0, abcd0), 0xffffffffffffffff)
                    {
                        let aa := or(abcd, shl(64, abcd))
                        abcd0 := and(
                            add(
                                add(abcd0, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(abcd, s2), and(s3, or(abcd, s2)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 192))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 32)))
                        let y := mload(add(w, 288))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 256)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(efgh0, shl(64, efgh0))
                        s7 := add(
                            add(s7, xor(s6, and(efgh0, xor(efgh, s6)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0xa2bfe8a14cf10364, wt))
                        )
                    }
                    s3 := and(add(s3, s7), 0xffffffffffffffff)
                    {
                        let aa := or(abcd0, shl(64, abcd0))
                        s7 := and(
                            add(
                                add(s7, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(abcd0, abcd), and(s2, or(abcd0, abcd)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 224))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 64)))
                        let y := mload(add(w, 320))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 288)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s3, shl(64, s3))
                        s6 := add(
                            add(s6, xor(efgh, and(s3, xor(efgh0, efgh)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0xa81a664bbc423001, wt))
                        )
                    }
                    s2 := and(add(s2, s6), 0xffffffffffffffff)
                    {
                        let aa := or(s7, shl(64, s7))
                        s6 := and(
                            add(
                                add(s6, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s7, abcd0), and(abcd, or(s7, abcd0)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 256))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 96)))
                        let y := mload(add(w, 352))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 320)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s2, shl(64, s2))
                        efgh := add(
                            add(efgh, xor(efgh0, and(s2, xor(s3, efgh0)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0xc24b8b70d0f89791, wt))
                        )
                    }
                    abcd := and(add(abcd, efgh), 0xffffffffffffffff)
                    {
                        let aa := or(s6, shl(64, s6))
                        efgh := and(
                            add(
                                add(efgh, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s6, s7), and(abcd0, or(s6, s7)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 288))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 128)))
                        let y := mload(add(w, 384))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 352)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(abcd, shl(64, abcd))
                        efgh0 := add(
                            add(efgh0, xor(s3, and(abcd, xor(s2, s3)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0xc76c51a30654be30, wt))
                        )
                    }
                    abcd0 := and(add(abcd0, efgh0), 0xffffffffffffffff)
                    {
                        let aa := or(efgh, shl(64, efgh))
                        efgh0 := and(
                            add(
                                add(efgh0, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(efgh, s6), and(s7, or(efgh, s6)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 320))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 160)))
                        let y := mload(add(w, 416))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 384)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(abcd0, shl(64, abcd0))
                        s3 := add(
                            add(s3, xor(s2, and(abcd0, xor(abcd, s2)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0xd192e819d6ef5218, wt))
                        )
                    }
                    s7 := and(add(s7, s3), 0xffffffffffffffff)
                    {
                        let aa := or(efgh0, shl(64, efgh0))
                        s3 := and(
                            add(
                                add(s3, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(efgh0, efgh), and(s6, or(efgh0, efgh)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 352))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 192)))
                        let y := mload(add(w, 448))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 416)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s7, shl(64, s7))
                        s2 := add(
                            add(s2, xor(abcd, and(s7, xor(abcd0, abcd)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0xd69906245565a910, wt))
                        )
                    }
                    s6 := and(add(s6, s2), 0xffffffffffffffff)
                    {
                        let aa := or(s3, shl(64, s3))
                        s2 := and(
                            add(
                                add(s2, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s3, efgh0), and(efgh, or(s3, efgh0)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 384))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 224)))
                        let y := mload(add(w, 480))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 448)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s6, shl(64, s6))
                        abcd := add(
                            add(abcd, xor(abcd0, and(s6, xor(s7, abcd0)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0xf40e35855771202a, wt))
                        )
                    }
                    efgh := and(add(efgh, abcd), 0xffffffffffffffff)
                    {
                        let aa := or(s2, shl(64, s2))
                        abcd := and(
                            add(
                                add(abcd, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s2, s3), and(efgh0, or(s2, s3)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 416))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 256)))
                        let y := mload(add(w, 0))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 480)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(efgh, shl(64, efgh))
                        abcd0 := add(
                            add(abcd0, xor(s7, and(efgh, xor(s6, s7)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x106aa07032bbd1b8, wt))
                        )
                    }
                    efgh0 := and(add(efgh0, abcd0), 0xffffffffffffffff)
                    {
                        let aa := or(abcd, shl(64, abcd))
                        abcd0 := and(
                            add(
                                add(abcd0, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(abcd, s2), and(s3, or(abcd, s2)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 448))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 288)))
                        let y := mload(add(w, 32))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 0)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(efgh0, shl(64, efgh0))
                        s7 := add(
                            add(s7, xor(s6, and(efgh0, xor(efgh, s6)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x19a4c116b8d2d0c8, wt))
                        )
                    }
                    s3 := and(add(s3, s7), 0xffffffffffffffff)
                    {
                        let aa := or(abcd0, shl(64, abcd0))
                        s7 := and(
                            add(
                                add(s7, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(abcd0, abcd), and(s2, or(abcd0, abcd)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 480))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 320)))
                        let y := mload(add(w, 64))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 32)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s3, shl(64, s3))
                        s6 := add(
                            add(s6, xor(efgh, and(s3, xor(efgh0, efgh)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x1e376c085141ab53, wt))
                        )
                    }
                    s2 := and(add(s2, s6), 0xffffffffffffffff)
                    {
                        let aa := or(s7, shl(64, s7))
                        s6 := and(
                            add(
                                add(s6, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s7, abcd0), and(abcd, or(s7, abcd0)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 0))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 352)))
                        let y := mload(add(w, 96))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 64)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s2, shl(64, s2))
                        efgh := add(
                            add(efgh, xor(efgh0, and(s2, xor(s3, efgh0)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x2748774cdf8eeb99, wt))
                        )
                    }
                    abcd := and(add(abcd, efgh), 0xffffffffffffffff)
                    {
                        let aa := or(s6, shl(64, s6))
                        efgh := and(
                            add(
                                add(efgh, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s6, s7), and(abcd0, or(s6, s7)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 32))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 384)))
                        let y := mload(add(w, 128))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 96)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(abcd, shl(64, abcd))
                        efgh0 := add(
                            add(efgh0, xor(s3, and(abcd, xor(s2, s3)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x34b0bcb5e19b48a8, wt))
                        )
                    }
                    abcd0 := and(add(abcd0, efgh0), 0xffffffffffffffff)
                    {
                        let aa := or(efgh, shl(64, efgh))
                        efgh0 := and(
                            add(
                                add(efgh0, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(efgh, s6), and(s7, or(efgh, s6)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 64))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 416)))
                        let y := mload(add(w, 160))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 128)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(abcd0, shl(64, abcd0))
                        s3 := add(
                            add(s3, xor(s2, and(abcd0, xor(abcd, s2)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x391c0cb3c5c95a63, wt))
                        )
                    }
                    s7 := and(add(s7, s3), 0xffffffffffffffff)
                    {
                        let aa := or(efgh0, shl(64, efgh0))
                        s3 := and(
                            add(
                                add(s3, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(efgh0, efgh), and(s6, or(efgh0, efgh)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 96))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 448)))
                        let y := mload(add(w, 192))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 160)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s7, shl(64, s7))
                        s2 := add(
                            add(s2, xor(abcd, and(s7, xor(abcd0, abcd)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x4ed8aa4ae3418acb, wt))
                        )
                    }
                    s6 := and(add(s6, s2), 0xffffffffffffffff)
                    {
                        let aa := or(s3, shl(64, s3))
                        s2 := and(
                            add(
                                add(s2, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s3, efgh0), and(efgh, or(s3, efgh0)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 128))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 480)))
                        let y := mload(add(w, 224))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 192)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s6, shl(64, s6))
                        abcd := add(
                            add(abcd, xor(abcd0, and(s6, xor(s7, abcd0)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x5b9cca4f7763e373, wt))
                        )
                    }
                    efgh := and(add(efgh, abcd), 0xffffffffffffffff)
                    {
                        let aa := or(s2, shl(64, s2))
                        abcd := and(
                            add(
                                add(abcd, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s2, s3), and(efgh0, or(s2, s3)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 160))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 0)))
                        let y := mload(add(w, 256))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 224)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(efgh, shl(64, efgh))
                        abcd0 := add(
                            add(abcd0, xor(s7, and(efgh, xor(s6, s7)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x682e6ff3d6b2b8a3, wt))
                        )
                    }
                    efgh0 := and(add(efgh0, abcd0), 0xffffffffffffffff)
                    {
                        let aa := or(abcd, shl(64, abcd))
                        abcd0 := and(
                            add(
                                add(abcd0, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(abcd, s2), and(s3, or(abcd, s2)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 192))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 32)))
                        let y := mload(add(w, 288))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 256)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(efgh0, shl(64, efgh0))
                        s7 := add(
                            add(s7, xor(s6, and(efgh0, xor(efgh, s6)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x748f82ee5defb2fc, wt))
                        )
                    }
                    s3 := and(add(s3, s7), 0xffffffffffffffff)
                    {
                        let aa := or(abcd0, shl(64, abcd0))
                        s7 := and(
                            add(
                                add(s7, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(abcd0, abcd), and(s2, or(abcd0, abcd)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 224))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 64)))
                        let y := mload(add(w, 320))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 288)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s3, shl(64, s3))
                        s6 := add(
                            add(s6, xor(efgh, and(s3, xor(efgh0, efgh)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x78a5636f43172f60, wt))
                        )
                    }
                    s2 := and(add(s2, s6), 0xffffffffffffffff)
                    {
                        let aa := or(s7, shl(64, s7))
                        s6 := and(
                            add(
                                add(s6, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s7, abcd0), and(abcd, or(s7, abcd0)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 256))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 96)))
                        let y := mload(add(w, 352))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 320)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s2, shl(64, s2))
                        efgh := add(
                            add(efgh, xor(efgh0, and(s2, xor(s3, efgh0)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x84c87814a1f0ab72, wt))
                        )
                    }
                    abcd := and(add(abcd, efgh), 0xffffffffffffffff)
                    {
                        let aa := or(s6, shl(64, s6))
                        efgh := and(
                            add(
                                add(efgh, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s6, s7), and(abcd0, or(s6, s7)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 288))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 128)))
                        let y := mload(add(w, 384))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 352)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(abcd, shl(64, abcd))
                        efgh0 := add(
                            add(efgh0, xor(s3, and(abcd, xor(s2, s3)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x8cc702081a6439ec, wt))
                        )
                    }
                    abcd0 := and(add(abcd0, efgh0), 0xffffffffffffffff)
                    {
                        let aa := or(efgh, shl(64, efgh))
                        efgh0 := and(
                            add(
                                add(efgh0, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(efgh, s6), and(s7, or(efgh, s6)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 320))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 160)))
                        let y := mload(add(w, 416))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 384)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(abcd0, shl(64, abcd0))
                        s3 := add(
                            add(s3, xor(s2, and(abcd0, xor(abcd, s2)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x90befffa23631e28, wt))
                        )
                    }
                    s7 := and(add(s7, s3), 0xffffffffffffffff)
                    {
                        let aa := or(efgh0, shl(64, efgh0))
                        s3 := and(
                            add(
                                add(s3, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(efgh0, efgh), and(s6, or(efgh0, efgh)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 352))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 192)))
                        let y := mload(add(w, 448))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 416)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s7, shl(64, s7))
                        s2 := add(
                            add(s2, xor(abcd, and(s7, xor(abcd0, abcd)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0xa4506cebde82bde9, wt))
                        )
                    }
                    s6 := and(add(s6, s2), 0xffffffffffffffff)
                    {
                        let aa := or(s3, shl(64, s3))
                        s2 := and(
                            add(
                                add(s2, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s3, efgh0), and(efgh, or(s3, efgh0)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 384))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 224)))
                        let y := mload(add(w, 480))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 448)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s6, shl(64, s6))
                        abcd := add(
                            add(abcd, xor(abcd0, and(s6, xor(s7, abcd0)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0xbef9a3f7b2c67915, wt))
                        )
                    }
                    efgh := and(add(efgh, abcd), 0xffffffffffffffff)
                    {
                        let aa := or(s2, shl(64, s2))
                        abcd := and(
                            add(
                                add(abcd, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s2, s3), and(efgh0, or(s2, s3)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 416))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 256)))
                        let y := mload(add(w, 0))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 480)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(efgh, shl(64, efgh))
                        abcd0 := add(
                            add(abcd0, xor(s7, and(efgh, xor(s6, s7)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0xc67178f2e372532b, wt))
                        )
                    }
                    efgh0 := and(add(efgh0, abcd0), 0xffffffffffffffff)
                    {
                        let aa := or(abcd, shl(64, abcd))
                        abcd0 := and(
                            add(
                                add(abcd0, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(abcd, s2), and(s3, or(abcd, s2)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 448))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 288)))
                        let y := mload(add(w, 32))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 0)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(efgh0, shl(64, efgh0))
                        s7 := add(
                            add(s7, xor(s6, and(efgh0, xor(efgh, s6)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0xca273eceea26619c, wt))
                        )
                    }
                    s3 := and(add(s3, s7), 0xffffffffffffffff)
                    {
                        let aa := or(abcd0, shl(64, abcd0))
                        s7 := and(
                            add(
                                add(s7, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(abcd0, abcd), and(s2, or(abcd0, abcd)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 480))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 320)))
                        let y := mload(add(w, 64))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 32)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s3, shl(64, s3))
                        s6 := add(
                            add(s6, xor(efgh, and(s3, xor(efgh0, efgh)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0xd186b8c721c0c207, wt))
                        )
                    }
                    s2 := and(add(s2, s6), 0xffffffffffffffff)
                    {
                        let aa := or(s7, shl(64, s7))
                        s6 := and(
                            add(
                                add(s6, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s7, abcd0), and(abcd, or(s7, abcd0)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 0))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 352)))
                        let y := mload(add(w, 96))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 64)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s2, shl(64, s2))
                        efgh := add(
                            add(efgh, xor(efgh0, and(s2, xor(s3, efgh0)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0xeada7dd6cde0eb1e, wt))
                        )
                    }
                    abcd := and(add(abcd, efgh), 0xffffffffffffffff)
                    {
                        let aa := or(s6, shl(64, s6))
                        efgh := and(
                            add(
                                add(efgh, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s6, s7), and(abcd0, or(s6, s7)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 32))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 384)))
                        let y := mload(add(w, 128))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 96)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(abcd, shl(64, abcd))
                        efgh0 := add(
                            add(efgh0, xor(s3, and(abcd, xor(s2, s3)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0xf57d4f7fee6ed178, wt))
                        )
                    }
                    abcd0 := and(add(abcd0, efgh0), 0xffffffffffffffff)
                    {
                        let aa := or(efgh, shl(64, efgh))
                        efgh0 := and(
                            add(
                                add(efgh0, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(efgh, s6), and(s7, or(efgh, s6)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 64))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 416)))
                        let y := mload(add(w, 160))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 128)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(abcd0, shl(64, abcd0))
                        s3 := add(
                            add(s3, xor(s2, and(abcd0, xor(abcd, s2)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x06f067aa72176fba, wt))
                        )
                    }
                    s7 := and(add(s7, s3), 0xffffffffffffffff)
                    {
                        let aa := or(efgh0, shl(64, efgh0))
                        s3 := and(
                            add(
                                add(s3, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(efgh0, efgh), and(s6, or(efgh0, efgh)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 96))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 448)))
                        let y := mload(add(w, 192))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 160)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s7, shl(64, s7))
                        s2 := add(
                            add(s2, xor(abcd, and(s7, xor(abcd0, abcd)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x0a637dc5a2c898a6, wt))
                        )
                    }
                    s6 := and(add(s6, s2), 0xffffffffffffffff)
                    {
                        let aa := or(s3, shl(64, s3))
                        s2 := and(
                            add(
                                add(s2, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s3, efgh0), and(efgh, or(s3, efgh0)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 128))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 480)))
                        let y := mload(add(w, 224))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 192)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s6, shl(64, s6))
                        abcd := add(
                            add(abcd, xor(abcd0, and(s6, xor(s7, abcd0)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x113f9804bef90dae, wt))
                        )
                    }
                    efgh := and(add(efgh, abcd), 0xffffffffffffffff)
                    {
                        let aa := or(s2, shl(64, s2))
                        abcd := and(
                            add(
                                add(abcd, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s2, s3), and(efgh0, or(s2, s3)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 160))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 0)))
                        let y := mload(add(w, 256))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 224)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(efgh, shl(64, efgh))
                        abcd0 := add(
                            add(abcd0, xor(s7, and(efgh, xor(s6, s7)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x1b710b35131c471b, wt))
                        )
                    }
                    efgh0 := and(add(efgh0, abcd0), 0xffffffffffffffff)
                    {
                        let aa := or(abcd, shl(64, abcd))
                        abcd0 := and(
                            add(
                                add(abcd0, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(abcd, s2), and(s3, or(abcd, s2)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 192))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 32)))
                        let y := mload(add(w, 288))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 256)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(efgh0, shl(64, efgh0))
                        s7 := add(
                            add(s7, xor(s6, and(efgh0, xor(efgh, s6)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x28db77f523047d84, wt))
                        )
                    }
                    s3 := and(add(s3, s7), 0xffffffffffffffff)
                    {
                        let aa := or(abcd0, shl(64, abcd0))
                        s7 := and(
                            add(
                                add(s7, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(abcd0, abcd), and(s2, or(abcd0, abcd)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 224))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 64)))
                        let y := mload(add(w, 320))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 288)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s3, shl(64, s3))
                        s6 := add(
                            add(s6, xor(efgh, and(s3, xor(efgh0, efgh)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x32caab7b40c72493, wt))
                        )
                    }
                    s2 := and(add(s2, s6), 0xffffffffffffffff)
                    {
                        let aa := or(s7, shl(64, s7))
                        s6 := and(
                            add(
                                add(s6, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s7, abcd0), and(abcd, or(s7, abcd0)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 256))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 96)))
                        let y := mload(add(w, 352))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 320)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s2, shl(64, s2))
                        efgh := add(
                            add(efgh, xor(efgh0, and(s2, xor(s3, efgh0)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x3c9ebe0a15c9bebc, wt))
                        )
                    }
                    abcd := and(add(abcd, efgh), 0xffffffffffffffff)
                    {
                        let aa := or(s6, shl(64, s6))
                        efgh := and(
                            add(
                                add(efgh, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s6, s7), and(abcd0, or(s6, s7)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 288))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 128)))
                        let y := mload(add(w, 384))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 352)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(abcd, shl(64, abcd))
                        efgh0 := add(
                            add(efgh0, xor(s3, and(abcd, xor(s2, s3)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x431d67c49c100d4c, wt))
                        )
                    }
                    abcd0 := and(add(abcd0, efgh0), 0xffffffffffffffff)
                    {
                        let aa := or(efgh, shl(64, efgh))
                        efgh0 := and(
                            add(
                                add(efgh0, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(efgh, s6), and(s7, or(efgh, s6)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 320))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 160)))
                        let y := mload(add(w, 416))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 384)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(abcd0, shl(64, abcd0))
                        s3 := add(
                            add(s3, xor(s2, and(abcd0, xor(abcd, s2)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x4cc5d4becb3e42b6, wt))
                        )
                    }
                    s7 := and(add(s7, s3), 0xffffffffffffffff)
                    {
                        let aa := or(efgh0, shl(64, efgh0))
                        s3 := and(
                            add(
                                add(s3, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(efgh0, efgh), and(s6, or(efgh0, efgh)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 352))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 192)))
                        let y := mload(add(w, 448))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 416)
                        let wt := and(add(s1, add(s0, mload(p))), 0xffffffffffffffff)
                        mstore(p, wt)
                        let ee := or(s7, shl(64, s7))
                        s2 := add(
                            add(s2, xor(abcd, and(s7, xor(abcd0, abcd)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x597f299cfc657e2a, wt))
                        )
                    }
                    s6 := and(add(s6, s2), 0xffffffffffffffff)
                    {
                        let aa := or(s3, shl(64, s3))
                        s2 := and(
                            add(
                                add(s2, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s3, efgh0), and(efgh, or(s3, efgh0)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 384))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 224)))
                        let y := mload(add(w, 480))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 448)
                        let wt := add(s1, add(s0, mload(p)))
                        let ee := or(s6, shl(64, s6))
                        abcd := add(
                            add(abcd, xor(abcd0, and(s6, xor(s7, abcd0)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x5fcb6fab3ad6faec, wt))
                        )
                    }
                    efgh := and(add(efgh, abcd), 0xffffffffffffffff)
                    {
                        let aa := or(s2, shl(64, s2))
                        abcd := and(
                            add(
                                add(abcd, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                                or(and(s2, s3), and(efgh0, or(s2, s3)))
                            ),
                            0xffffffffffffffff
                        )
                    }
                }
                {
                    {
                        let x := mload(add(w, 416))
                        let xx := or(x, shl(64, x))
                        let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, 256)))
                        let y := mload(add(w, 0))
                        let yy := or(y, shl(64, y))
                        let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))
                        let p := add(w, 480)
                        let wt := add(s1, add(s0, mload(p)))
                        let ee := or(efgh, shl(64, efgh))
                        abcd0 := add(
                            add(abcd0, xor(s7, and(efgh, xor(s6, s7)))),
                            add(shr(14, xor(ee, shr(4, xor(ee, shr(23, ee))))), add(0x6c44198c4a475817, wt))
                        )
                    }
                    efgh0 := add(efgh0, abcd0)
                    {
                        let aa := or(abcd, shl(64, abcd))
                        abcd0 := add(
                            add(abcd0, shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))),
                            or(and(abcd, s2), and(s3, or(abcd, s2)))
                        )
                    }
                }
                abcd := or(or(shl(192, abcd0), shl(128, abcd)), or(shl(64, s2), s3))
                efgh := or(or(shl(192, efgh0), shl(128, efgh)), or(shl(64, s6), s7))
                // end generated: sha512 rounds
            }

            /// SHA-512 of len bytes at ptr, continuing from the state (abcd0, efgh0)
            /// after prefixBytes. Pads in place: the caller owns 160 bytes past ptr + len.
            function sha512Message(base, ptr, len, abcd0, efgh0, prefixBytes) -> abcd, efgh {
                {
                    let end := add(ptr, len)
                    mstore(end, shl(248, 0x80))
                    for { let p := add(end, 32) } lt(p, add(ptr, and(add(len, 144), not(127)))) { p := add(p, 32) } {
                        mstore(p, 0)
                    }
                }
                let blockEnd := add(ptr, and(add(len, 144), not(127)))
                {
                    let lengthWord := sub(blockEnd, 32)
                    let kept := and(mload(lengthWord), not(0xffffffffffffffffffffffffffffffff))
                    mstore(lengthWord, or(kept, shl(3, add(prefixBytes, len))))
                }
                abcd := abcd0
                efgh := efgh0
                for {} lt(ptr, blockEnd) { ptr := add(ptr, 128) } {
                    abcd, efgh := sha512Block(abcd, efgh, ptr, add(base, SCHEDULE))
                }
            }

            // ------------------------------------------------ tweakable hashes (section 11.2)

            /// F on the first node slot of the hash buffer, written to out.
            function hashF(base, n, adrs, out) -> ok {
                mstore(add(base, 54), adrs)
                ok := staticcall(gas(), 2, base, add(86, n), out, 32)
            }

            /// H on the two node slots of the hash buffer, written to out.
            function hashH(base, n, adrs, out) -> ok {
                mstore(add(base, 54), adrs)
                switch n
                case 16 { ok := staticcall(gas(), 2, base, 118, out, 32) }
                default {
                    // One block after the PK.seed block: ADRSc || M2, 0x80, zeros,
                    // and the bit length of the 150 + 2n bytes hashed.
                    mstore(add(base, add(86, shl(1, n))), shl(248, 0x80))
                    mstore(add(base, 160), shl(3, add(150, shl(1, n))))
                    let abcd, efgh :=
                        sha512Block(
                            mload(add(base, MIDSTATE)),
                            mload(add(base, add(MIDSTATE, 32))),
                            add(base, 64),
                            add(base, SCHEDULE)
                        )
                    mstore(out, abcd)
                    ok := 1
                }
            }

            /// T_l on the first items slots of the T buffer, written to out.
            function hashT(base, n, adrs, items, out) -> ok {
                mstore(add(base, add(T_BUFFER, 54)), adrs)
                switch n
                case 16 { ok := staticcall(gas(), 2, add(base, T_BUFFER), add(86, shl(4, items)), out, 32) }
                default {
                    let abcd, efgh :=
                        sha512Message(
                            base,
                            add(base, add(T_BUFFER, 64)),
                            add(22, mul(items, n)),
                            mload(add(base, MIDSTATE)),
                            mload(add(base, add(MIDSTATE, 32))),
                            128
                        )
                    mstore(out, abcd)
                    ok := 1
                }
            }

            /// H_msg on R || PK.seed || PK.root || M' at prefix: m bytes to DIGEST.
            /// MGF1 reuses the buffer: R || PK.seed || inner digest || counter.
            function hashMessage(base, packed, prefix, totalBytes) -> ok {
                let seedEnd := add(prefix, shl(1, and(packed, 0xff)))
                switch and(packed, 0xff)
                case 16 {
                    ok := staticcall(gas(), 2, prefix, totalBytes, seedEnd, 32)
                    let m := and(shr(SHIFT_M, packed), 0xff)
                    for { let counter := 0 } lt(shl(5, counter), m) { counter := add(counter, 1) } {
                        mstore(add(seedEnd, 32), shl(224, counter))
                        let out := add(add(base, DIGEST), shl(5, counter))
                        ok := and(ok, staticcall(gas(), 2, prefix, add(sub(seedEnd, prefix), 36), out, 32))
                    }
                }
                default {
                    let abcd, efgh := sha512Message(base, prefix, totalBytes, SHA512_IV_ABCD, SHA512_IV_EFGH, 0)
                    mstore(seedEnd, abcd)
                    mstore(add(seedEnd, 32), efgh)
                    mstore(add(seedEnd, 64), 0)
                    abcd, efgh :=
                        sha512Message(base, prefix, add(sub(seedEnd, prefix), 68), SHA512_IV_ABCD, SHA512_IV_EFGH, 0)
                    mstore(add(base, DIGEST), abcd)
                    mstore(add(base, add(DIGEST, 32)), efgh)
                    ok := 1
                }
            }

            // ------------------------------------------------ WOTS+, XMSS, FORS

            /// Algorithm 5 from digit to w - 1 on the n = inputBytes - 86 bytes at
            /// calldata src; the chain end is written to out.
            function chain(base, inputBytes, adrs, digit, src, out) -> ok {
                ok := 1
                switch digit
                case 15 { calldatacopy(out, src, sub(inputBytes, 86)) }
                default {
                    let slot := add(base, 86)
                    calldatacopy(slot, src, sub(inputBytes, 86))
                    let adrsAt := add(base, 54)
                    adrs := or(adrs, digit)
                    // 14 - digit hashes in the slot, four per iteration after the
                    // remainder, then the last to out.
                    let last := add(adrs, sub(14, digit))
                    if and(sub(14, digit), 1) {
                        mstore(adrsAt, adrs)
                        pop(staticcall(gas(), 2, base, inputBytes, slot, 32))
                        adrs := add(adrs, 1)
                    }
                    if and(sub(14, digit), 2) {
                        mstore(adrsAt, adrs)
                        pop(staticcall(gas(), 2, base, inputBytes, slot, 32))
                        mstore(adrsAt, add(adrs, 1))
                        pop(staticcall(gas(), 2, base, inputBytes, slot, 32))
                        adrs := add(adrs, 2)
                    }
                    for {} lt(adrs, last) { adrs := add(adrs, 4) } {
                        mstore(adrsAt, adrs)
                        pop(staticcall(gas(), 2, base, inputBytes, slot, 32))
                        mstore(adrsAt, add(adrs, 1))
                        pop(staticcall(gas(), 2, base, inputBytes, slot, 32))
                        mstore(adrsAt, add(adrs, 2))
                        pop(staticcall(gas(), 2, base, inputBytes, slot, 32))
                        mstore(adrsAt, add(adrs, 3))
                        pop(staticcall(gas(), 2, base, inputBytes, slot, 32))
                    }
                    mstore(adrsAt, adrs)
                    pop(staticcall(gas(), 2, base, inputBytes, out, 32))
                }
            }

            /// Sum of the 64 nibbles of x.
            function nibbleSum(x) -> sum {
                let nibbles := 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
                let bytePairs := 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
                let halves := 0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
                let s := add(and(x, nibbles), and(shr(4, x), nibbles))
                s := add(and(s, bytePairs), and(shr(8, s), bytePairs))
                s := add(and(s, halves), and(shr(16, s), halves))
                sum := shr(224, mul(s, 0x0000000100000001000000010000000100000001000000010000000100000001))
            }

            /// Lines 1 to 9 and 11 to 14 of algorithm 8: the len chain ends of the
            /// WOTS+ signature at sigOffset on the message at NODE, into the T buffer.
            function wotsChains(base, n, adrs, sigOffset) -> ok {
                let message := and(mload(add(base, NODE)), not(sub(shl(sub(256, shl(3, n)), 1), 1)))
                let inputBytes := add(86, n)
                ok := 1
                for { let i := 0 } lt(i, shl(1, n)) { i := add(i, 1) } {
                    let digit := and(shr(sub(252, shl(2, i)), message), 15)
                    let out := add(add(base, add(T_BUFFER, 86)), mul(i, n))
                    ok := and(ok, chain(base, inputBytes, or(adrs, shl(32, i)), digit, add(sigOffset, mul(i, n)), out))
                }
                // csum = sum of (w - 1 - digit) over len1 = 2n digits, shifted left by 4.
                let csum := shl(4, sub(mul(30, n), nibbleSum(message)))
                ok := and(ok, checksumChains(base, n, adrs, sigOffset, csum))
            }

            /// The len2 = 3 checksum chains (digits of csum, most significant first).
            function checksumChains(base, n, adrs, sigOffset, csum) -> ok {
                ok := 1
                for { let j := 0 } lt(j, 3) { j := add(j, 1) } {
                    let i := add(shl(1, n), j)
                    let out := add(add(base, add(T_BUFFER, 86)), mul(i, n))
                    let digit := and(shr(sub(12, shl(2, j)), csum), 15)
                    ok := and(ok, chain(base, add(86, n), or(adrs, shl(32, i)), digit, add(sigOffset, mul(i, n)), out))
                }
            }

            /// The tree climb of algorithms 11 and 17: from the node in slot
            /// (index & 1) of the hash buffer up height = nHeight >> 8 levels
            /// (n = nHeight & 0xff); the root goes to out.
            function climb(base, nHeight, adrsTree, index, authOffset, out) -> ok {
                ok := 1
                let n := and(nHeight, 0xff)
                let slots := add(base, 86)
                // The tree height field (bits 32..63) runs from 1 to height; the
                // last level hashes to out.
                let lastAdrs := or(adrsTree, shl(32, shr(8, nHeight)))
                adrsTree := or(adrsTree, shl(32, 1))
                switch n
                case 16 {
                    for {} lt(adrsTree, lastAdrs) { adrsTree := add(adrsTree, 0x100000000) } {
                        calldatacopy(add(slots, shl(4, iszero(and(index, 1)))), authOffset, 16)
                        index := shr(1, index)
                        authOffset := add(authOffset, 16)
                        mstore(add(base, 54), or(adrsTree, index))
                        pop(staticcall(gas(), 2, base, 118, add(slots, shl(4, and(index, 1))), 32))
                    }
                    calldatacopy(add(slots, shl(4, iszero(and(index, 1)))), authOffset, 16)
                    mstore(add(base, 54), or(adrsTree, shr(1, index)))
                    pop(staticcall(gas(), 2, base, 118, out, 32))
                }
                default {
                    for {} lt(adrsTree, lastAdrs) { adrsTree := add(adrsTree, 0x100000000) } {
                        calldatacopy(add(slots, mul(iszero(and(index, 1)), n)), authOffset, n)
                        index := shr(1, index)
                        authOffset := add(authOffset, n)
                        pop(hashH(base, n, or(adrsTree, index), add(slots, mul(and(index, 1), n))))
                    }
                    calldatacopy(add(slots, mul(iszero(and(index, 1)), n)), authOffset, n)
                    pop(hashH(base, n, or(adrsTree, shr(1, index)), out))
                }
            }

            /// Algorithm 11 for one hypertree layer: the XMSS root to NODE.
            function xmssRoot(base, n, hPrime, layerTree, idxLeaf, sigOffset) -> ok {
                ok := wotsChains(base, n, or(layerTree, shl(64, idxLeaf)), sigOffset)
                let leafSlot := add(add(base, 86), mul(and(idxLeaf, 1), n))
                ok := and(
                    ok,
                    hashT(base, n, or(or(layerTree, shl(96, 1)), shl(64, idxLeaf)), add(shl(1, n), 3), leafSlot)
                )
                let authOffset := add(sigOffset, mul(add(shl(1, n), 3), n))
                ok := and(
                    ok,
                    climb(base, or(n, shl(8, hPrime)), or(layerTree, shl(96, 2)), idxLeaf, authOffset, add(base, NODE))
                )
            }

            /// Bits i a to (i + 1) a of md: the leaf index of FORS tree i.
            function forsLeafIndex(base, a, i) -> leaf {
                let bitOffset := mul(i, a)
                let window := shl(and(bitOffset, 7), mload(add(add(base, DIGEST), shr(3, bitOffset))))
                leaf := or(shl(a, i), shr(sub(256, a), window))
            }

            /// Lines 2 to 18 of algorithm 17 for tree i: its root to slot i of the T buffer.
            function forsTree(base, packed, adrsFors, i, treeOffset) -> ok {
                let n := and(packed, 0xff)
                let a := and(shr(SHIFT_A, packed), 0xff)
                let leaf := forsLeafIndex(base, a, i)
                calldatacopy(add(base, 86), treeOffset, n)
                ok := hashF(base, n, or(adrsFors, leaf), add(add(base, 86), mul(and(leaf, 1), n)))
                let root := add(add(base, add(T_BUFFER, 86)), mul(i, n))
                ok := and(ok, climb(base, or(n, shl(8, a)), adrsFors, leaf, add(treeOffset, n), root))
            }

            /// Algorithm 17: the FORS public key to NODE.
            function forsPk(base, packed, adrsFors, forsOffset) -> ok {
                let k := and(shr(SHIFT_K, packed), 0xff)
                let treeBytes := mul(add(and(shr(SHIFT_A, packed), 0xff), 1), and(packed, 0xff))
                ok := 1
                for { let i := 0 } lt(i, k) { i := add(i, 1) } {
                    ok := and(ok, forsTree(base, packed, adrsFors, i, add(forsOffset, mul(i, treeBytes))))
                }
                let adrsRoots := or(and(adrsFors, not(shl(96, 0xff))), shl(96, 4))
                ok := and(ok, hashT(base, and(packed, 0xff), adrsRoots, k, add(base, NODE)))
            }

            /// Algorithm 13 without the final comparison: the top root to NODE.
            function hypertree(base, packed, htOffset, idxTree, idxLeaf) -> ok {
                let n := and(packed, 0xff)
                let hPrime := and(shr(SHIFT_H_PRIME, packed), 0xff)
                ok := 1
                for { let layer := 0 } lt(layer, and(shr(SHIFT_D, packed), 0xff)) { layer := add(layer, 1) } {
                    ok := and(ok, xmssRoot(base, n, hPrime, or(shl(168, layer), shl(104, idxTree)), idxLeaf, htOffset))
                    // profile-mark: add(4, layer)
                    htOffset := add(htOffset, mul(add(hPrime, add(shl(1, n), 3)), n))
                    idxLeaf := and(idxTree, sub(shl(hPrime, 1), 1))
                    idxTree := shr(hPrime, idxTree)
                }
            }

            /// PK.seed || zeros in the hash and T buffers; for SHA-512 the round
            /// constants and the midstate after the block PK.seed || zeros(128 - n).
            function setup(base, n, pkOffset) {
                mstore(base, 0)
                mstore(add(base, 32), 0)
                calldatacopy(base, pkOffset, n)
                let tb := add(base, T_BUFFER)
                mstore(tb, 0)
                mstore(add(tb, 32), 0)
                mstore(add(tb, 64), 0)
                mstore(add(tb, 96), 0)
                calldatacopy(tb, pkOffset, n)
                if iszero(eq(n, 16)) {
                    let abcd, efgh := sha512Block(SHA512_IV_ABCD, SHA512_IV_EFGH, tb, add(base, SCHEDULE))
                    mstore(add(base, MIDSTATE), abcd)
                    mstore(add(base, add(MIDSTATE, 32)), efgh)
                }
            }

            /// Lines 7 to 13 of algorithm 20: idx_tree and idx_leaf from the digest.
            function digestIndices(base, packed) -> idxTree, idxLeaf {
                let hPrime := and(shr(SHIFT_H_PRIME, packed), 0xff)
                let treeBits := mul(hPrime, sub(and(shr(SHIFT_D, packed), 0xff), 1))
                let mdBits := mul(and(shr(SHIFT_A, packed), 0xff), and(shr(SHIFT_K, packed), 0xff))
                let treeAt := add(add(base, DIGEST), shr(3, add(mdBits, 7)))
                let treeBytes := shr(3, add(treeBits, 7))
                idxTree := and(shr(sub(256, shl(3, treeBytes)), mload(treeAt)), sub(shl(treeBits, 1), 1))
                let leafBytes := shr(3, add(hPrime, 7))
                idxLeaf := and(shr(sub(256, shl(3, leafBytes)), mload(add(treeAt, treeBytes))), sub(shl(hPrime, 1), 1))
            }

            /// k (1 + a) n: the length of SIG_FORS.
            function forsBytes(packed) -> bytes {
                bytes := mul(
                    mul(and(shr(SHIFT_K, packed), 0xff), add(and(shr(SHIFT_A, packed), 0xff), 1)),
                    and(packed, 0xff)
                )
            }

            /// Lines 14 to 18 of algorithm 20 up to the root comparison.
            function signatureRoot(base, packed, sigOffset) -> ok {
                let idxTree, idxLeaf := digestIndices(base, packed)
                let forsOffset := add(sigOffset, and(packed, 0xff))
                ok := forsPk(base, packed, or(or(shl(104, idxTree), shl(96, 3)), shl(64, idxLeaf)), forsOffset)
                // profile-mark: 3
                ok := and(ok, hypertree(base, packed, add(forsOffset, forsBytes(packed)), idxTree, idxLeaf))
            }

            /// H_msg(R, PK.seed, PK.root, M') with R || PK.seed || PK.root copied
            /// in front of M'.
            function digestMessage(base, packed, pkOffset, sigOffset, message, messageBytes) -> ok {
                let prefix := sub(message, mul(3, and(packed, 0xff)))
                calldatacopy(prefix, sigOffset, and(packed, 0xff))
                calldatacopy(add(prefix, and(packed, 0xff)), pkOffset, shl(1, and(packed, 0xff)))
                ok := hashMessage(base, packed, prefix, add(sub(message, prefix), messageBytes))
            }

            function run(packed, pkOffset, sigOffset, message, messageBytes) -> result {
                let base := mload(0x40)
                mstore(0x40, add(base, SCRATCH_BYTES))
                // profile-mark: 0
                setup(base, and(packed, 0xff), pkOffset)
                // profile-mark: 1
                let ok := digestMessage(base, packed, pkOffset, sigOffset, message, messageBytes)
                // profile-mark: 2
                ok := and(ok, signatureRoot(base, packed, sigOffset))
                let rootShift := sub(256, shl(3, and(packed, 0xff)))
                let root := shr(rootShift, calldataload(add(pkOffset, and(packed, 0xff))))
                result := and(ok, eq(shr(rootShift, mload(add(base, NODE))), root))
                // profile-mark: 31
            }

            valid := run(params, publicKey.offset, signature.offset, mPrime, mPrimeBytes)
        }
    }
}
