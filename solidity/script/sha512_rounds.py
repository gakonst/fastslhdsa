#!/usr/bin/env python3
"""Writes the body of sha512Rounds in src/SLHDSACore.sol between its
"generated: sha512 rounds" markers: the 80 SHA-512 rounds unrolled with the
eight state lanes kept unpacked in Yul variables rotated at generation time,
four 32-byte block loads for W[0..15], a 16-word circular schedule expanded
inline for W[16..79], and literal round constants (script/sha512_constants.py).
Usage: script/sha512_rounds.py [--check] from solidity/."""
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from sha512_constants import K  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parent.parent
CORE = ROOT / "src" / "SLHDSACore.sol"
BEGIN = "// generated: sha512 rounds (script/sha512_rounds.py)"
END = "// end generated: sha512 rounds"
BASE_INDENT = " " * 16
MASK = "0xffffffffffffffff"
VARS = ["abcd0", "abcd", "s2", "s3", "efgh0", "efgh", "s6", "s7"]


def fmt_add_t1(indent, h, ch_expr, sigma1_expr, k_lit):
    one = f"{indent}{h} := add(add({h}, {ch_expr}), add({sigma1_expr}, add({k_lit}, wt)))"
    if len(one) <= 120:
        return [one]
    return [
        f"{indent}{h} := add(",
        f"{indent}    add({h}, {ch_expr}),",
        f"{indent}    add({sigma1_expr}, add({k_lit}, wt))",
        f"{indent})",
    ]


def fmt_update_h(indent, h, sigma0_expr, maj_expr, masked):
    inner = f"add(add({h}, {sigma0_expr}), {maj_expr})"
    one = f"{indent}{h} := and({inner}, {MASK})" if masked else f"{indent}{h} := {inner}"
    if len(one) <= 120:
        return [one]
    add_one = f"add({h}, {sigma0_expr})"
    if not masked:
        return [
            f"{indent}{h} := add(",
            f"{indent}    {add_one},",
            f"{indent}    {maj_expr}",
            f"{indent})",
        ]
    return [
        f"{indent}{h} := and(",
        f"{indent}    add(",
        f"{indent}        {add_one},",
        f"{indent}        {maj_expr}",
        f"{indent}    ),",
        f"{indent}    {MASK}",
        f"{indent})",
    ]


def round_lines(t, indent, wt_lines):
    a, b, c, d, e, f, g, h = (VARS[(i - t) % 8] for i in range(8))
    lines = [f"{indent}{{"]
    inner = indent + "    "
    lines += [f"{inner}{line}" for line in wt_lines]
    lines.append(f"{inner}let ee := or({e}, shl(64, {e}))")
    ch_expr = f"xor({g}, and({e}, xor({f}, {g})))"
    sigma1_expr = "shr(14, xor(ee, shr(4, xor(ee, shr(23, ee)))))"
    lines += fmt_add_t1(inner, h, ch_expr, sigma1_expr, f"0x{K[t]:016x}")
    lines.append(f"{indent}}}")
    if t < 79:
        lines.append(f"{indent}{d} := and(add({d}, {h}), {MASK})")
    else:
        lines.append(f"{indent}{d} := add({d}, {h})")
    lines.append(f"{indent}{{")
    lines.append(f"{inner}let aa := or({a}, shl(64, {a}))")
    sigma0_expr = "shr(28, xor(aa, shr(6, xor(aa, shr(5, aa)))))"
    maj_expr = f"or(and({a}, {b}), and({c}, or({a}, {b})))"
    lines += fmt_update_h(inner, h, sigma0_expr, maj_expr, t < 79)
    lines.append(f"{indent}}}")
    return lines


def generated():
    lines = [
        BEGIN,
        f"let s3 := and(abcd0, {MASK})",
        "let s2 := shr(192, shl(128, abcd0))",
        "abcd := shr(192, shl(64, abcd0))",
        "abcd0 := shr(192, abcd0)",
        f"let s7 := and(efgh0, {MASK})",
        "let s6 := shr(192, shl(128, efgh0))",
        "efgh := shr(192, shl(64, efgh0))",
        "efgh0 := shr(192, efgh0)",
    ]
    for grp in range(4):
        lines.append("{")
        lines.append(f"    let blk := mload(add(blockPtr, {32 * grp}))")
        for j in range(4):
            t = 4 * grp + j
            if j == 0:
                wt_expr = "shr(192, blk)"
            elif j == 1:
                wt_expr = "shr(192, shl(64, blk))"
            elif j == 2:
                wt_expr = "shr(192, shl(128, blk))"
            else:
                wt_expr = f"and(blk, {MASK})"
            wt_lines = [f"let wt := {wt_expr}", f"mstore(add(w, {32 * t}), wt)"]
            lines.append("    {")
            lines += round_lines(t, "        ", wt_lines)
            lines.append("    }")
        lines.append("}")
    for t in range(16, 80):
        p_off = 32 * (t % 16)
        o2 = 32 * ((t - 2) % 16)
        o7 = 32 * ((t - 7) % 16)
        o15 = 32 * ((t - 15) % 16)
        wt_lines = [
            f"let x := mload(add(w, {o2}))",
            "let xx := or(x, shl(64, x))",
            f"let s1 := add(xor(shr(6, x), shr(19, xor(xx, shr(42, xx)))), mload(add(w, {o7})))",
            f"let y := mload(add(w, {o15}))",
            "let yy := or(y, shl(64, y))",
            "let s0 := xor(shr(7, y), shr(1, xor(yy, shr(7, yy))))",
            f"let p := add(w, {p_off})",
        ]
        if t < 78:
            wt_lines.append(f"let wt := and(add(s1, add(s0, mload(p))), {MASK})")
            wt_lines.append("mstore(p, wt)")
        else:
            wt_lines.append("let wt := add(s1, add(s0, mload(p)))")
        lines.append("{")
        lines += round_lines(t, "    ", wt_lines)
        lines.append("}")
    lines.append("abcd := or(or(shl(192, abcd0), shl(128, abcd)), or(shl(64, s2), s3))")
    lines.append("efgh := or(or(shl(192, efgh0), shl(128, efgh)), or(shl(64, s6), s7))")
    lines.append(END)
    return "\n".join(BASE_INDENT + line for line in lines)


def main():
    source = CORE.read_text()
    start = source.index(BASE_INDENT + BEGIN)
    end = source.index(END, start) + len(END)
    updated = source[:start] + generated() + source[end:]
    if "--check" in sys.argv:
        if updated != source:
            sys.exit("stale: src/SLHDSACore.sol rounds (run script/sha512_rounds.py)")
        return
    CORE.write_text(updated)


if __name__ == "__main__":
    main()
