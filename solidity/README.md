# SLH-DSA verifier in Solidity

On-chain verification of SLH-DSA signatures (FIPS 205) for the six SHA-2
parameter sets, byte-exact with the standard: it accepts exactly the signatures
the fastslhdsa Zig library (and any FIPS 205 signer) produces and rejects
everything else. No storage, no allocation beyond the free memory pointer, no
dependencies.

| Library | Set | n | h | d | h' | a | k | m | public key | signature |
|---|---|---|---|---|---|---|---|---|---|---|
| `SLHDSA_SHA2_128s` | SLH-DSA-SHA2-128s | 16 | 63 | 7 | 9 | 12 | 14 | 30 | 32 B | 7,856 B |
| `SLHDSA_SHA2_128f` | SLH-DSA-SHA2-128f | 16 | 66 | 22 | 3 | 6 | 33 | 34 | 32 B | 17,088 B |
| `SLHDSA_SHA2_192s` | SLH-DSA-SHA2-192s | 24 | 63 | 7 | 9 | 14 | 17 | 39 | 48 B | 16,224 B |
| `SLHDSA_SHA2_192f` | SLH-DSA-SHA2-192f | 24 | 66 | 22 | 3 | 8 | 33 | 42 | 48 B | 35,664 B |
| `SLHDSA_SHA2_256s` | SLH-DSA-SHA2-256s | 32 | 64 | 8 | 8 | 14 | 22 | 47 | 64 B | 29,792 B |
| `SLHDSA_SHA2_256f` | SLH-DSA-SHA2-256f | 32 | 68 | 17 | 4 | 9 | 35 | 49 | 64 B | 49,856 B |

All use lg_w = 4. The SHAKE sets are not provided (see [SHAKE](#shake)).

## Usage

```solidity
import {SLHDSA_SHA2_128s} from "fastslhdsa/SLHDSA_SHA2_128s.sol";
import {PreHash} from "fastslhdsa/PreHash.sol";

contract Example {
    function check(bytes calldata publicKey, bytes calldata message, bytes calldata signature)
        external
        view
        returns (bool)
    {
        // publicKey = PK.seed || PK.root (2n bytes); context up to 255 bytes.
        return SLHDSA_SHA2_128s.verify(publicKey, message, "", signature);
    }
}
```

Every set library has the same functions:

| Function | FIPS 205 |
|---|---|
| `verify(publicKey, message, context, signature)` | slh_verify (algorithm 24) |
| `verifyMemory(publicKey, bytes memory message, context, signature)` | slh_verify, message built on chain |
| `verifyPrehashSha256(publicKey, message, context, signature)` | hash_slh_verify (algorithm 25), PH = SHA-256 computed on chain |
| `verifyPrehashed(publicKey, uint8 preHash, digest, context, signature)` | hash_slh_verify with PH(M) computed by the caller; `preHash` is one of the 12 `PreHash` identifiers (last OID arc), and the digest length must match it |
| `verifyInternal(publicKey, mPrime, signature)` | slh_verify_internal (algorithm 20) on a formatted M' |

Arguments are `bytes calldata` at any offset; the signature is read in place,
never copied.

**Malformed input returns false and never reverts**: a public key or signature
of the wrong length, a context longer than 255 bytes, an unknown pre-hash
identifier or a digest of the wrong length. This matches FIPS 205 (which returns
false for a signature of the wrong length or a context over 255 bytes) and suits
ERC-1271-style callers that must not revert. Tests:
`test_wrongSignatureLengths`, `test_wrongPublicKeyLengths`, `test_context256Rejected`, `test_prehashedRejectsBadFunctionOrDigestLength`.

Deployable contracts (`src/SLHDSAVerifier.sol`): `SLHDSAVerifier` (SHA2-128s) and
`SLHDSAVerifier_SHA2_{128f,192s,192f,256s,256f}`, exposing the functions above plus an
ERC-7913 entry point `verify(bytes key, bytes32 hash, bytes signature) returns (bytes4)`
that verifies the 32-byte hash as the message with an empty context and returns
the selector or `0xffffffff`. An ERC-1271 account holding an SLH-DSA key can
answer `isValidSignature` through it.

Deploy and check one signature on a local node:

```
anvil &
forge script script/Deploy.s.sol --rpc-url http://127.0.0.1:8545 --broadcast \
  --private-key 0xac0974bec39a17e36ba4a6b4d238ff944bacb478cbed5efcae784d7bf4f2ff80
```

## Installing

Foundry (`forge install` clones the whole repository; the Solidity sources are
under `solidity/src`):

```
forge install gakonst/fastslhdsa
echo 'fastslhdsa/=lib/fastslhdsa/solidity/src/' >> remappings.txt
```

Soldeer, as a git dependency (in `foundry.toml`):

```toml
[dependencies]
fastslhdsa = { version = "0.1.0", git = "https://github.com/gakonst/fastslhdsa.git", rev = "<commit>" }
```

with the remapping `fastslhdsa/=dependencies/fastslhdsa-0.1.0/solidity/src/`.
The project has no submodules or packages of its own, so either needs nothing else.

## Gas

Gas of the verification alone (measured with `gasleft()` inside the call: no
calldata, ABI decoding or call cost), optimiser on, 200 runs, EVM osaka.
Gas is deterministic; it varies between signatures only with the WOTS+ chain
lengths. "Fixtures" are the checked-in signatures (16 pure ones for 128s, 4 for
128f, 2 for the others); "fresh" are new signatures from the Zig library over
FFI (`SLHDSA_GAS_SAMPLES=200 forge test --ffi --mt test_gasDistribution -vv`).

| Set | solc 0.8.38 median | min / max | Solar 0.3.1 median | reference (solc / Solar) |
|---|---|---|---|---|
| SHA2-128s | **675,926** | 646,186 / 707,273 (16 fixtures) | **646,280** | 24,366,653 / 6,369,465 |
| SHA2-128s fresh, 200 | 679,660 | 630,327 / 733,710 | | |
| SHA2-128f | 1,964,950 | 1,913,690 / 1,982,429 | 1,882,347 | 79,699,736 / 32,197,578 |
| SHA2-128f fresh, 40 | 1,943,764 | 1,864,589 / 2,033,181 | | |
| SHA2-192s | 13,767,672 | 13,730,948 / 13,804,397 | 11,636,981 | 349,334,275 / 244,703,700 |
| SHA2-192f | 21,716,648 | | 18,507,555 | |
| SHA2-256s | 19,165,286 | | 16,206,616 | |
| SHA2-256f | 26,544,226 | | 22,550,696 | |

Worst case: a WOTS+ chain set costs at most 510 F calls per layer (all 32
message digits 0 and the resulting checksum) against about 270 on average, so
an adversarial input is bounded by d x 510 F calls plus the fixed FORS and tree
work; the largest of 200 random signatures was 8% above the median.

The SHA-512 sets are expensive because H, T and H_msg use SHA-512, which has no
precompile: one SHA-512 block costs about 34,300 gas in Yul (solc; about 28,800
with Solar) against 208 for an F through the SHA-256 precompile. **EIP-7825 (osaka)
caps a transaction at 16,777,216 gas**: SHA2-128s, SHA2-128f and SHA2-192s fit
with solc, and SHA2-256s also fits when compiled with Solar.

Phases, SHA2-128s, fixture 0 (solc; `snapshots/verify_SHA2-128s.json`):

| Phase | gas |
|---|---|
| setup (PK.seed buffers) | 595 |
| H_msg (SHA-256 + MGF1) | 878 |
| FORS (14 trees: 14 F + 168 H + T_k) | 75,709 |
| hypertree layers 0..6 | 101,517 / 78,962 / 86,612 / 78,674 / 86,319 / 97,709 / 83,010 |
| hypertree total | 612,803 |
| root comparison | 336 |

Calldata of a `verify` call carrying the signature (EIP-2028, 16 gas per nonzero
byte): SHA2-128s 127,144 gas, 128f 274,276, 192s 260,844, 192f 570,856,
256s 477,428, 256f 797,780. The EIP-7623 floor (21,000 + 10 per token) is
338,860 for 128s and does not bind, since execution dominates. A whole
transaction verifying a SHA2-128s signature on anvil: 826,218 gas (`cast estimate`).

Where the gas goes, and why: ~2,100 tweakable hashes per SHA2-128s
verification, each a STATICCALL to the SHA-256 precompile at 100 (warm) + 108
(four input words: PK.seed || zeros || ADRSc || message is 102 bytes, fixed by
FIPS 205) = 208 gas, about 440,000 gas in total; the rest is about 110 gas of
address arithmetic and memory per hash. The midstate of the constant PK.seed
block cannot be reused through the precompile.

Comparison: no published on-chain verifier for the FIPS 205 table-2 SHA-2 sets
was found. [nconsigny/SPHINCS-](https://github.com/nconsigny/SPHINCS-) reports
about 142,000 gas for its FIPS 205 SHA-2 verifier (accepting NIST ACVP vectors) at the
parameter set SLH-DSA-SHA2-128-24 (h = 22, d = 1, a = 24, k = 6, w = 4), which
needs about 280 tweakable hashes (about 500 gas per hash), and 94,000 to 276,000
gas for keccak256-based variants that are not FIPS 205. This verifier runs the
table-2 sets at about 320 gas per hash.

## Design

`SLHDSAReference` mirrors the standard's algorithms (4, 5, 8, 11, 13, 17, 20,
24, 25) one to one in plain Solidity for every SHA-2 set, with a readable
SHA-512 (`Sha512Reference`). It is the oracle.

`SLHDSACore` is the optimised verifier, one inline-assembly block (`memory-safe`,
compiled with the legacy pipeline and Solar; via-IR hits `solc` Yul optimizer
memory pressure on the unrolled 80-round inline-schedule block) shared by the
six set libraries, which pass their parameters as one packed constant:

- Every tweakable hash input lives in one buffer, PK.seed || zeros || ADRSc ||
  two n-byte slots. The 22-byte compressed address is rewritten with one
  `mstore` per hash, and the precompile writes each output straight into the slot
  of the next input (the climb puts a node left or right by the index bit).
- WOTS+ chains are unrolled four steps per iteration; chain ends go straight
  into the T_len input. Digits come from shifts; the checksum from a SWAR
  nibble sum.
- For n = 24 and 32, H, T_l and H_msg use a Yul SHA-512 started from the
  midstate of the PK.seed block, with the eight 64-bit state lanes unpacked in
  Yul variables rotated at generation time, 4 x 32-byte block loads for
  W[0..15], a 16-word circular schedule expanded inline, and the 80 rounds
  unrolled with literal constants (generated by `script/sha512_rounds.py`).
- Precompile success flags are not checked: each call forwards all but 1/64 of
  the gas, so a failing call leaves under cost / 63 + 1 gas and the frame runs
  out of gas before it can return (`test_gasLimitSweep` checks 600 gas limits).

## SHAKE

The SHAKE sets cannot use the `keccak256` opcode: SHAKE256 runs the same
Keccak-f[1600] permutation but pads with 0x1f instead of 0x01 and squeezes any
length, so a FIPS 205 SHAKE verifier must run the permutation in EVM code.
`test/Shake.t.sol` measures a round-unrolled Yul Keccak-f[1600] (checked against
the opcode and FIPS 202): 111,651 gas per permutation (97,385 with Solar).
SLH-DSA-SHAKE-128s verification needs about 2,119 permutations, about 237
million gas, far above a block, so no SHAKE set is shipped (and no
keccak256-based variant is shipped under a FIPS 205 name).

## Tests

`forge test` (no dependencies; `test/utils/Test.sol` declares the cheatcodes used):

- `Acvp.t.sol`: the NIST ACVP sigVer vectors in `../vectors/acvp/sigVer`, all 42
  cases of every SHA-2 set (pure, pre-hash with all 12 functions, internal;
  expected failures included), for the reference and the optimised verifier.
  Pre-hash digests the EVM cannot compute come from
  `test/fixtures/acvp_prehash_digests.json` (`script/acvp_digests.py`).
- `Fixtures.t.sol`: signatures from the Zig library through its C ABI
  (`test/fixtures/*.json`, regenerate with `zig build lib -Doptimize=ReleaseFast`
  at the repository root, then `script/fixtures.py write`): both verifiers accept
  each, and one-bit changes of signature, key, message and context are rejected.
- `Properties.t.sol`: fuzzed bit flips (signature, message, context, key, also on
  SHA2-256s), extended messages, wrong lengths, context 255 accepted and 256
  rejected, empty message and context, pre-hash domain separation, gas-limit
  sweep, and differential fuzzing of the optimised against the reference verifier.
- `Invariant.t.sol`: no changed input ever verifies.
- `Sha512.t.sol`: the core's SHA-512 (extracted by `script/test_libraries.py`)
  against FIPS 180-4 answers, block boundaries and the reference.
- `Verifier.t.sol`: the contracts, ERC-7913, and the deployment script.
- `Gas.t.sol`: the gas tables above, written to `snapshots/`; `.gas-snapshot` holds
  `forge snapshot` for the gas, verifier and SHA-512 tests.

## Checks and CI

`solidity/check` runs everything from any directory: generated files up to date,
`forge fmt --check`, solc build and the whole test-suite, gas snapshot checks,
Solar build and the test-suite under Solar. `solidity/check --quick` skips the
reference ACVP run and the Solar test-suite. `FORGE_THREADS=N` limits forge's threads.

Toolchain (pinned in `.tool-versions` and `foundry.toml`):

- Foundry v1.10.1: `foundryup --install v1.10.1`; release asset
  `foundry_v1.10.1_linux_amd64.tar.gz` sha256
  `577ba5548f74748c7e75bd324a98084b8812b1a34001b5c9527c832975ad06bc`. It installs
  `solar` 0.3.1 (commit a849fe3d) next to forge, which `--use solar` uses.
- solc 0.8.38 (`solc_version` in foundry.toml, downloaded by forge):
  `solc-linux-amd64-v0.8.38+commit.1835d247` sha256
  `65c3180a336eabb6bdc4bbd49cc405aeb233976964ae6c11fba2a6c8be8f3243`.
- Solar 0.3.1 standalone (optional): release asset
  `solar-x86_64-unknown-linux-gnu.tar.gz` sha256
  `0a620c9da5918c773a8630a8a25da83ee2b6101dcf53b7eea304af96b41e8b4a`.
- python3 (standard library only) for the generator checks.

Inputs outside `solidity/`: the tests read `vectors/acvp/sigVer/*.json`. Only fixture
regeneration needs the C library (`zig-out/lib/libfastslhdsa.so`); CI does not.

Runtime and memory: see SOLAR_NOTES.md for compile times; the full check took 42 s
wall time on 4 vCPUs with FORGE_THREADS=2 on an idle machine (the reference ACVP
run, the slowest suite, took 23 s there and about 9 minutes under heavy load),
with a peak resident size of 186 MB per process.

Solar: see [SOLAR_NOTES.md](SOLAR_NOTES.md).

Source of the ACVP vectors: NIST ACVP-Server (see ../vectors/README.md).
