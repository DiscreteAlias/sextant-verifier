"""Rebuild every example from a formula. No imports from the checkers."""

from itertools import product
from pathlib import Path

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"


def certificate(dims, entries, claim="ame", m=1):
    rows = [" ".join(map(str, idx)) + " " + value for idx, value in entries]
    header = [
        "AMECERT 1", "claim " + claim, "dims " + " ".join(map(str, dims)),
        f"field cyclotomic {m}", f"terms {len(rows)}",
    ]
    return ("\n".join(header + rows) + "\n").encode("ascii")


def examples():
    endpoints = [((a,) * 4, "0:1") for a in range(2)]
    yield "ghz4", "PASS", certificate([2] * 4, endpoints, "uniform 1")
    yield "ghz4-ame", "FAIL", certificate([2] * 4, endpoints)
    yield "bell-i", "PASS", certificate([2, 2], [((0, 0), "0:1"), ((1, 1), "1:1")], m=4)

    # omega^2 = -1 - omega in the power basis for m=3.
    phase = ["0:1", "1:1", "0:-1 1:-1"]
    fourier = [((a, b), phase[a * b % 3]) for a, b in product(range(3), repeat=2)]
    yield "fourier3", "PASS", certificate([3, 3], fourier, m=3)

    lines = [((a, b, (a + b) % 3, (a + 2*b) % 3), "0:1")
             for a, b in product(range(3), repeat=2)]
    yield "four-qutrits", "PASS", certificate([3] * 4, lines)

    cycle = []
    for x in product(range(2), repeat=5):
        parity = sum(x[i-1] * x[i] for i in range(5)) % 2
        cycle.append((x, "0:-1" if parity else "0:1"))
    yield "cycle5", "PASS", certificate([2] * 5, cycle)


def additional_cases():
    ghz = (EXAMPLES / "ghz4.cert").read_bytes()
    bell = (EXAMPLES / "bell-i.cert").read_bytes()
    fourier = (EXAMPLES / "fourier3.cert").read_bytes()

    yield "product", "FAIL", certificate([2, 2], [((0, 0), "0:1")])
    yield "unequal weights", "FAIL", bell.replace(b"1:1", b"1:2")
    yield "coherent product", "FAIL", certificate(
        [2, 2], [(x, "0:1") for x in product(range(2), repeat=2)])
    yield "wrong phase", "FAIL", fourier.replace(b"0:-1 1:-1", b"1:1", 1)
    yield "unequal local dimensions", "PASS", bell.replace(b"dims 2 2", b"dims 2 3")
    yield "unbalanced cut", "PASS", certificate(
        [2, 2, 2, 9], [((a, b, c, 4*a + 2*b + c), "0:1")
                       for a, b, c in product(range(2), repeat=3)])
    # Equal rows in norm, orthogonal over Z. Forces multiple moduli in C.
    h = 10**17
    yield "large rotation", "PASS", certificate(
        [2, 2], [((0, 0), f"0:{h}"), ((0, 1), "0:1"),
                 ((1, 0), "0:-1"), ((1, 1), f"0:{h}")])
    yield "large near miss", "FAIL", certificate(
        [2, 2], [((0, 0), f"0:{h}"), ((1, 1), f"0:{h+1}")])
    yield "composite conductor", "PASS", bell.replace(b"cyclotomic 4", b"cyclotomic 12")
    yield "prime power conductor", "PASS", bell.replace(b"cyclotomic 4", b"cyclotomic 9")
    yield "empty", "REJECT", b""
    yield "partial header", "REJECT", b"AMECERT 1\n"
    yield "non-ascii", "REJECT", b"\xff" + ghz
    yield "crlf", "REJECT", ghz.replace(b"\n", b"\r\n")
    yield "missing final LF", "REJECT", ghz[:-1]
    yield "empty line", "REJECT", ghz + b"\n"
    yield "trailing data", "REJECT", ghz + b"more\n"
    yield "double space", "REJECT", ghz.replace(b"dims ", b"dims  ")
    yield "bad version", "REJECT", ghz.replace(b"AMECERT 1", b"AMECERT 2")
    yield "bad claim", "REJECT", ghz.replace(b"uniform", b"maximal")
    yield "alias at half", "REJECT", ghz.replace(b"uniform 1", b"uniform 2")
    yield "wide k", "REJECT", ghz.replace(b"uniform 1", b"uniform 4294967297")
    yield "invalid dimension", "REJECT", ghz.replace(b"dims 2", b"dims 1")
    yield "leading zero", "REJECT", ghz.replace(b"dims 2", b"dims 02")
    yield "bad field", "REJECT", bell.replace(b"cyclotomic", b"real")
    yield "redundant conductor", "REJECT", bell.replace(b"cyclotomic 4", b"cyclotomic 6")
    yield "term count", "REJECT", ghz.replace(b"terms 2", b"terms 3")
    yield "out of range", "REJECT", ghz.replace(b"1 1 1 1", b"1 1 1 2")
    yield "duplicate", "REJECT", ghz.replace(b"1 1 1 1", b"0 0 0 0")
    yield "out of order", "REJECT", ghz.replace(b"0 0 0 0 0:1\n1 1 1 1", b"1 1 1 1 0:1\n0 0 0 0")
    yield "bad exponent", "REJECT", bell.replace(b"1:1", b"2:1")
    yield "repeated exponent", "REJECT", bell.replace(b"1:1", b"1:1 1:1")
    yield "missing coefficient", "REJECT", ghz.replace(b"0:1", b"0:", 1)
    yield "zero coefficient", "REJECT", ghz.replace(b"0:1", b"0:0", 1)
    yield "plus sign", "REJECT", ghz.replace(b"0:1", b"0:+1", 1)
    yield "double minus", "REJECT", ghz.replace(b"0:1", b"0:--1", 1)
    yield "negative pivot", "REJECT", ghz.replace(b"0:1", b"0:-1", 1)
    yield "common factor", "REJECT", ghz.replace(b"0:1", b"0:2")
    yield "rational in Q(i)", "REJECT", ghz.replace(b"cyclotomic 1", b"cyclotomic 4")
    yield "proper subfield", "REJECT", bell.replace(
        b"cyclotomic 4", b"cyclotomic 8").replace(b"1:1", b"2:1")
    yield "conductor limit", "UNSUPPORTED", bell.replace(b"cyclotomic 4", b"cyclotomic 4099")


def cases():
    for name, expected, generated in examples():
        actual = (EXAMPLES / (name + ".cert")).read_bytes()
        if actual != generated:
            raise ValueError(f"{name}.cert differs from its formula")
        yield name, expected, actual
    yield from additional_cases()
