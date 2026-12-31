"""Verify an AMECERT 1 pure-state certificate using only Python integers.

The input supplies sparse amplitudes, dimensions and a claim. We derive
the subsystems, reconstruct each partial trace and check it exactly in
Z[zeta_m]. See FORMAT.md for the encoding and mathematical convention.
"""

import hashlib
import itertools
import math
import re
import sys

_EXIT = {"PASS": 0, "FAIL": 1, "REJECT": 1, "UNSUPPORTED": 2, "PRECONDITION": 3}


class _Verdict(Exception):
    word = "PRECONDITION"


class _Reject(_Verdict):
    word = "REJECT"


class _Fail(_Verdict):
    word = "FAIL"


class _Unsupported(_Verdict):
    word = "UNSUPPORTED"


class _Precondition(_Verdict):
    word = "PRECONDITION"


# Implementation limits. An unsupported input has no mathematical verdict.
_MAX_FILE_BYTES = 1 << 28  # input size
_MAX_M = 4096              # conductor: divisor-chain Phi_m cost is ~O(m^2)
_MAX_TERMS = 1 << 22       # entry count
_MAX_SITES = 64            # parties
_MAX_SUBSETS = 1 << 16     # candidate subsets enumerated for R(dims, k)
_MAX_MARGINAL_DIM = 1 << 16    # D_S per required subset
_MAX_MARGINAL_BITS = 1 << 33   # packed marginal, in bits
_MAX_AMPLITUDE_BITS = 1 << 33  # packed amplitudes and conjugates, in bits
_MAX_TOKEN_DIGITS = 5000   # decimal digits per integer token


def _check_width(digits):
    runtime_cap = sys.get_int_max_str_digits()
    limit = min(_MAX_TOKEN_DIGITS, runtime_cap or _MAX_TOKEN_DIGITS)
    if len(digits) > limit:
        raise _Unsupported(f"integer token longer than {limit} digits")


def _uint(tok, rule):
    _check_width(tok)
    if not tok.isdigit() or (len(tok) > 1 and tok[0] == "0"):
        raise _Reject(f"{rule}: bad unsigned integer token {tok[:32]!r}")
    return int(tok)


def _coef(tok):
    body = tok.removeprefix("-")
    _check_width(body)
    if not body.isdigit() or body[0] == "0":
        raise _Reject(f"R14: expected a nonzero coefficient, got {tok[:32]!r}")
    return int(tok)


# ---------------------------------------------------------------------------
# Number theory.

def _factorize(m):
    """Distinct prime factors with exponents, by trial division (m <= _MAX_M)."""
    fac = []
    d, mm = 2, m
    while d * d <= mm:
        if mm % d == 0:
            e = 0
            while mm % d == 0:
                mm //= d
                e += 1
            fac.append((d, e))
        d += 1
    if mm > 1:
        fac.append((mm, 1))
    return fac


def _phi_of(m, fac=None):
    r = m
    for p, _ in (fac if fac is not None else _factorize(m)):
        r = r // p * (p - 1)
    return r


def _primitive_root(p):
    """Find a generator of the nonzero residues modulo a prime p > 2."""
    qs = [q for q, _ in _factorize(p - 1)]
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in qs):
            return g
    raise _Precondition(f"no primitive root modulo {p}: factorization invariant broken")


# ---------------------------------------------------------------------------
# Cyclotomic polynomials use dense integer lists in ascending degree.

def _divmod_monic(num, den):
    """Long division by a monic divisor; returns (quotient, remainder)."""
    num = list(num)
    dn = len(den) - 1
    if len(num) - 1 < dn:
        return [], num
    q = [0] * (len(num) - dn)
    for i in range(len(num) - 1, dn - 1, -1):
        c = num[i]
        if c:
            q[i - dn] = c
            base = i - dn
            for j in range(dn + 1):
                num[base + j] -= c * den[j]
    return q, num[:dn]


def _build_phi(m, phi):
    """Phi_m by the divisor chain, with E1-E3 established.

    E3: every division in the chain checked exact; E1: monic of degree phi(m)
    against an independently computed phi; E2: Phi_m | x^m - 1 re-checked on
    the finished polynomial.  Any failure is a PRECONDITION: in the exact
    strategy nothing observed on a corrupt Phi_m is trustworthy, in either
    direction.
    """
    divisors = [d for d in range(1, m + 1) if m % d == 0]
    table = {}
    for d in divisors:
        cur = [-1] + [0] * (d - 1) + [1]  # x^d - 1
        for e in divisors:
            if e < d and d % e == 0:
                cur, rem = _divmod_monic(cur, table[e])
                if any(rem):
                    raise _Precondition(
                        f"E3: inexact division in the divisor chain at d={d}, e={e}")
        table[d] = cur
    Phi = table[m]
    if len(Phi) != phi + 1 or Phi[-1] != 1:
        raise _Precondition("E1: Phi_m is not monic of degree phi(m)")
    _, rem = _divmod_monic([-1] + [0] * (m - 1) + [1], Phi)
    if any(rem):
        raise _Precondition("E2: Phi_m does not divide x^m - 1")
    # Sparse tail (coefficients below the leading 1) for the reduction loop.
    return [(j, c) for j, c in enumerate(Phi[:-1]) if c]


def _reduce(vec, tail, phi):
    """vec mod Phi_m, for a coefficient list of any length >= phi.

    Python integers retain exact coefficients through intermediate growth.
    Returns the reduced representative, length phi.
    """
    v = list(vec)
    for i in range(len(v) - 1, phi - 1, -1):
        c = v[i]
        if c:
            v[i] = 0
            base = i - phi
            for j, cj in tail:
                v[base + j] -= c * cj
    del v[phi:]
    return v


# ---------------------------------------------------------------------------
# Parse R1-R16 first. R17 requires the checked cyclotomic polynomial.

class _Cert:
    __slots__ = ("n", "dims", "ame", "k", "m", "s", "idxs", "aids", "amps",
                 "H", "T", "factors", "phi", "sha")

    @property
    def claim_text(self):
        return "ame" if self.ame else f"uniform {self.k}"


def _parse(data):
    if not data:
        raise _Reject("R1: empty file")
    if len(data) > _MAX_FILE_BYTES:
        raise _Unsupported("file exceeds size limit")
    # R1: US-ASCII, only LF and printable 0x20-0x7E (no CR, TAB, NUL, >=0x80).
    if not re.fullmatch(rb"[\x20-\x7E\n]+", data):
        raise _Reject("R1: byte outside LF + printable US-ASCII")
    # R2: ends with exactly one LF, nothing after it.
    if not data.endswith(b"\n"):
        raise _Reject("R2: file must end with exactly one LF after the last entry")
    text = data.decode("ascii")
    # R3: single-space separation, no leading/trailing space, no empty line.
    if text.startswith(" ") or "\n " in text:
        raise _Reject("R3: leading space")
    if " \n" in text:
        raise _Reject("R3: trailing space")
    if "  " in text:
        raise _Reject("R3: doubled space")
    if text.startswith("\n") or "\n\n" in text:
        raise _Reject("R3: empty line")

    lines = text.split("\n")[:-1]
    if len(lines) < 6:
        raise _Reject("R1: truncated: a certificate has five header lines and at least one entry")

    # R4
    if lines[0] != "AMECERT 1":
        raise _Reject("R4: first line must be exactly 'AMECERT 1'")
    # R5
    cf = lines[1].split(" ")
    if cf[0] != "claim":
        raise _Reject("R5: expected claim line")
    if cf == ["claim", "ame"]:
        ame, k_tok = True, None
    elif len(cf) == 3 and cf[1] == "uniform":
        ame, k_tok = False, cf[2]
    else:
        raise _Reject("R5: claim line must be 'claim ame' or 'claim uniform <k>'")
    # R6
    df = lines[2].split(" ")
    if df[0] != "dims" or len(df) < 3:
        raise _Reject("R6: need a dims line with n >= 2 fields")
    dims = [_uint(t, "R6") for t in df[1:]]
    if any(d < 2 for d in dims):
        raise _Reject("R6: every site dimension must be >= 2")
    n = len(dims)
    if n > _MAX_SITES:
        raise _Unsupported(f"more than {_MAX_SITES} parties")
    # R8
    ff = lines[3].split(" ")
    if len(ff) != 3 or ff[0] != "field" or ff[1] != "cyclotomic":
        raise _Reject("R8: field line must be 'field cyclotomic <m>'")
    m = _uint(ff[2], "R8")
    # R9 - decided before any cap, so an inadmissible huge m still REJECTs.
    if not (m == 1 or (m >= 3 and m % 4 != 2)):
        raise _Reject("R9: m must be 1, or >= 3 with m % 4 != 2")
    # R10 (token half)
    tf = lines[4].split(" ")
    if len(tf) != 2 or tf[0] != "terms":
        raise _Reject("R10: terms line must be 'terms <s>'")
    s = _uint(tf[1], "R10")
    if s < 1:
        raise _Reject("R10: terms must be >= 1")
    # R7, including the strict 'uniform k < floor(n/2)' half.
    nhalf = n // 2
    if ame:
        k = nhalf
    else:
        k = _uint(k_tok, "R5")
        if k < 1 or k > nhalf:
            raise _Reject("R7: claim k out of range (need 1 <= k <= floor(n/2))")
        if k == nhalf:
            raise _Reject("R7: at k = floor(n/2), use 'claim ame'")

    if m > _MAX_M:
        raise _Unsupported(f"conductor m={m} beyond this build's limit {_MAX_M}")
    if s > _MAX_TERMS:
        raise _Unsupported(f"terms={s} beyond this build's limit {_MAX_TERMS}")
    factors = _factorize(m)
    phi = _phi_of(m, factors)

    # R10: every term must have exactly one entry line.
    if len(lines) - 5 != s:
        raise _Reject("R10: terms count does not match the number of entry lines")

    idxs = []
    aids = []
    amps = []
    amp_index = {}
    H = 0
    T = 0
    prev = None
    for ln in range(5, 5 + s):
        f = lines[ln].split(" ")
        if len(f) < n + 1:
            raise _Reject("R11: short entry line (need n index fields and at least one pair)")
        it = []
        for j in range(n):
            v = _uint(f[j], "R11")
            if v >= dims[j]:
                raise _Reject("R11: index out of range for its site dimension")
            it.append(v)
        it = tuple(it)
        # R12: strictly ascending lexicographic order (equality = duplicate).
        if prev is not None and it <= prev:
            raise _Reject("R12: entry index tuples must be strictly ascending")
        prev = it
        pairs = []
        last_e = -1
        for tok in f[n:]:
            halves = tok.split(":")
            if len(halves) != 2:
                raise _Reject("R13: pair token must be '<e>:<c>'")
            e = _uint(halves[0], "R13")
            if e <= last_e:
                raise _Reject("R13: exponents within an entry must be strictly ascending")
            if e >= phi:
                raise _Reject("R13: exponent must be < phi(m)")
            last_e = e
            c = _coef(halves[1])
            pairs.append((e, c))
            ac = -c if c < 0 else c
            if ac > H:
                H = ac
        if len(pairs) > T:
            T = len(pairs)
        pairs = tuple(pairs)
        aid = amp_index.get(pairs)
        if aid is None:
            aid = len(amps)
            amps.append(pairs)
            amp_index[pairs] = aid
        idxs.append(it)
        aids.append(aid)

    # R15: pivot.
    p0 = amps[aids[0]]
    if len(p0) != 1 or p0[0][0] != 0 or p0[0][1] <= 0:
        raise _Reject("R15: first amplitude must be a single positive rational integer (pivot rule)")
    # R16: content - gcd over the multiset equals gcd over the
    # distinct amplitude values.
    g = 0
    for pairs in amps:
        for _, c in pairs:
            g = math.gcd(g, c)
    if g != 1:
        raise _Reject("R16: content of the coefficient vector must be 1")

    cert = _Cert()
    cert.n, cert.dims, cert.ame, cert.k = n, dims, ame, k
    cert.m, cert.s, cert.idxs, cert.aids, cert.amps = m, s, idxs, aids, amps
    cert.H, cert.T, cert.factors, cert.phi = H, T, factors, phi
    cert.sha = hashlib.sha256(data).hexdigest()
    return cert


# ---------------------------------------------------------------------------
# R17: check conductor minimality using the Galois action on amplitudes.

def _check_minimal_conductor(cert, tail):
    m, phi = cert.m, cert.phi
    if m == 1:
        return  # no prime factors; minimal by definition
    for p, e in cert.factors:
        mp = m // p
        if e >= 2:
            t, order = 1 + mp, p          # includes p = 2, where R9 forces 4 | m
        else:
            if p == 2:
                raise _Precondition("internal: m = 2 mod 4 survived R9")
            g = _primitive_root(p)
            inv = pow(mp % p, -1, p)
            t = (1 + mp * (((g - 1) * inv) % p)) % m
            order = p - 1
        # Verify the generator before using it:
        # t in the subgroup {t = 1 mod m/p}, nontrivial, and of order equal to
        # the subgroup size phi(m)/phi(m/p) - then <t> IS the descent group.
        if t % mp != 1 % mp or t % m == 1:
            raise _Precondition(f"descent generator congruence check failed at p={p}")
        if order != phi // _phi_of(mp):
            raise _Precondition(f"descent group size mismatch at p={p}")
        x = 1
        for j in range(1, order + 1):
            x = (x * t) % m
            if x == 1 and j < order:
                raise _Precondition(f"descent generator order too small at p={p}")
        if x != 1:
            raise _Precondition(f"descent generator order mismatch at p={p}")
        # sigma_t acts as the exponent map e -> e*t mod m.  All amplitudes
        # fixed <=> all entries lie in Q(zeta_{m/p}) <=> m is not minimal.
        all_fixed = True
        for pairs in cert.amps:
            diff = [0] * m
            for ee, c in pairs:
                diff[(ee * t) % m] += c
                diff[ee] -= c
            if any(_reduce(diff, tail, phi)):
                all_fixed = False
                break
        if all_fixed:
            raise _Reject(
                f"R17: m={m} is not minimal: all amplitudes are fixed by the "
                f"p={p} descent, so they lie in Q(zeta_{mp})")


# ---------------------------------------------------------------------------
# Check maximal eligible subsystems and keep one side of each balanced pair.

def _required_subsets(dims, k):
    n = len(dims)
    N = math.prod(dims)
    maximal = []
    seen = 0
    for size in range(1, k + 1):
        for S in itertools.combinations(range(n), size):
            seen += 1
            if seen > _MAX_SUBSETS:
                raise _Unsupported("required-subset enumeration beyond this build's limit")
            DS = math.prod(dims[j] for j in S)
            if DS * DS > N:
                continue
            if size < k:
                # Maximal iff no one-site extension stays in F (downward closure).
                inS = set(S)
                ext = DS * DS
                if any(ext * dims[b] * dims[b] <= N for b in range(n) if b not in inS):
                    continue
            maximal.append(S)
    msets = {frozenset(S) for S in maximal}
    allsites = frozenset(range(n))
    out = []
    for S in maximal:
        DS = math.prod(dims[j] for j in S)
        if DS * DS == N and (allsites - frozenset(S)) in msets and 0 not in S:
            continue  # balanced pair, both maximal: keep the side with the first site
        out.append(S)
    return out


# ---------------------------------------------------------------------------
# Pack polynomials by evaluation at 2^K. The coefficient bound B_led
# includes a factor of two for differences. Every product contributes at
# most T products of magnitude H^2 per coefficient, with at most s products
# of amplitudes per marginal entry. K leaves space for signed coefficients.

def _unpack(val, nslots, K, bound):
    mask = (1 << K) - 1
    half = 1 << (K - 1)
    full = 1 << K
    out = [0] * nslots
    for i in range(nslots):
        d = val & mask
        if d >= half:
            d -= full
        if d > bound or -d > bound:
            raise _Precondition("packing check: unpacked coefficient exceeds its bound")
        out[i] = d
        val = (val - d) >> K
    if val:
        raise _Precondition("packing check: nonzero residue after unpacking")
    return out


def _check_claim(cert, tail):
    dims, k, m, phi, s = cert.dims, cert.k, cert.m, cert.phi, cert.s
    n = cert.n
    idxs, aids, amps = cert.idxs, cert.aids, cert.amps
    subsets = _required_subsets(dims, k)

    slots = 2 * m  # every product v * conj(v') has degree <= m + phi - 2 < 2m
    B_led = 2 * s * cert.T * cert.H * cert.H
    K = ((B_led.bit_length() + 5) // 8 + 1) * 8       # byte-aligned, >= 5 spare bits
    alpha = slots * K + 8                             # per-cell stride in a packed row
    abytes = alpha // 8

    if len(amps) * 2 * m * K > _MAX_AMPLITUDE_BITS:
        raise _Unsupported("packed amplitudes beyond this build's memory limit")

    pv = []
    pc = []
    for pairs in amps:
        a = 0
        b = 0
        for e, c in pairs:
            a += c << (K * e)
            b += c << (K * ((m - e) % m))  # conjugation: zeta^e -> zeta^(m-e)
        pv.append(a)
        pc.append(b)

    def reduced_from_packed(val):
        vec = _unpack(val, slots, K, B_led)
        for i in range(m, slots):  # fold to Z[x]/(x^m - 1)
            vec[i - m] += vec[i]
        del vec[m:]
        return _reduce(vec, tail, phi)

    # <v|v> once; identical for every subset.
    counts = [0] * len(amps)
    for aid in aids:
        counts[aid] += 1
    ip_packed = 0
    for aid, cnt in enumerate(counts):
        if cnt:
            ip_packed += cnt * (pv[aid] * pc[aid])
    ip_red = reduced_from_packed(ip_packed)

    for S in subsets:
        sites1 = tuple(j + 1 for j in S)  # sites are 1-based in reports
        Sl = list(S)
        inS = set(S)
        Cl = [j for j in range(n) if j not in inS]
        DS = math.prod(dims[j] for j in Sl)
        if DS > _MAX_MARGINAL_DIM:
            raise _Unsupported("marginal dimension exceeds this build's limit")
        if DS * DS * alpha > _MAX_MARGINAL_BITS:
            raise _Unsupported("packed marginal beyond this build's memory limit")

        # Bucket entries by their S^c-part: two entries meet in
        # rho exactly when they share a bucket.  Index tuples are unique (R12),
        # so within a bucket every S-part value appears at most once.
        buckets = {}
        aseen = set()
        for i in range(s):
            it = idxs[i]
            a = 0
            for j in Sl:
                a = a * dims[j] + it[j]
            c = 0
            for j in Cl:
                c = c * dims[j] + it[j]
            aseen.add(a)
            bkt = buckets.get(c)
            if bkt is None:
                buckets[c] = [(a, aids[i])]
            else:
                bkt.append((a, aids[i]))

        # Z2, absent-cell instance: rho_aa = 0 iff no entry has
        # S-part a, and v != 0 forces some nonzero diagonal, so incomplete
        # support is already a disproof of diagonal constancy.
        if len(aseen) != DS:
            raise _Fail(
                f"subset {sites1} covers only {len(aseen)} of {DS} basis values (Z2)")

        # Accumulate whole rows of rho at once: R_B packs a bucket's conjugated
        # amplitudes at stride alpha by S-part, so pv_i * R_B lands every cell
        # (a_i, *) of that bucket in one multiply.
        rowacc = {}
        for blist in buckets.values():
            if len(blist) == 1:
                a, aid = blist[0]
                rowacc[a] = rowacc.get(a, 0) + ((pv[aid] * pc[aid]) << (alpha * a))
            else:
                rb = 0
                for a, aid in blist:
                    rb += pc[aid] << (alpha * a)
                for a, aid in blist:
                    rowacc[a] = rowacc.get(a, 0) + pv[aid] * rb

        # Per-slot offsets make every packed digit nonnegative so rows can be
        # opened with to_bytes/slicing instead of quadratic shifting.
        cell_off = (1 << (K - 1)) * (((1 << (slots * K)) - 1) // ((1 << K) - 1))
        row_off = cell_off * (((1 << (DS * alpha)) - 1) // ((1 << alpha) - 1))
        nbytes = DS * abytes + 16

        diag_ref = None
        for a in sorted(rowacc):
            try:
                bts = (rowacc[a] + row_off).to_bytes(nbytes, "little")
            except OverflowError:
                raise _Precondition("packing check: packed row out of range")
            for b in range(DS):
                cellv = int.from_bytes(bts[b * abytes:(b + 1) * abytes], "little") - cell_off
                if cellv == 0:
                    if b != a:
                        continue  # untouched cell: an empty sum is exactly zero
                    raise _Precondition("present diagonal cell vanished identically: arithmetic invariant broken")
                red = reduced_from_packed(cellv)
                if b == a:
                    if not any(red):
                        # sum of v*conj(v) over nonempty support is positive
                        # under every embedding, hence nonzero in Z[zeta_m]
                        raise _Precondition("present diagonal cell reduced to zero: arithmetic invariant broken")
                    if diag_ref is None:
                        diag_ref = red
                    elif red != diag_ref:
                        raise _Fail(f"subset {sites1}: marginal diagonal not constant (Z2)")
                else:
                    if any(red):
                        raise _Fail(f"subset {sites1}: off-diagonal marginal entry nonzero (Z1)")

        # After diagonal equality, the trace identity must hold. Disagreement
        # implicates the computation itself, so withhold a state verdict.
        if any(DS * x - y for x, y in zip(diag_ref, ip_red)):
            raise _Precondition("trace self-check failed after Z2 was established")

    return subsets


def _check_certificate(data):
    cert = _parse(data)                      # R1-R16 -> REJECT
    tail = _build_phi(cert.m, cert.phi)      # E1-E3 -> PRECONDITION
    _check_minimal_conductor(cert, tail)     # R17 -> REJECT
    subsets = _check_claim(cert, tail)       # Z1/Z2 -> FAIL, Z3 -> PRECONDITION
    noun = "subset" if len(subsets) == 1 else "subsets"
    return (f"{len(subsets)} required {noun} maximally mixed. "
            f"claim={cert.claim_text!r} sha256={cert.sha}")


def verify(data: bytes) -> tuple[str, str]:
    """Return (status, diagnostic) for the original bytes. Only PASS verifies."""
    if not isinstance(data, bytes):
        raise TypeError("verify expects certificate bytes")
    try:
        return "PASS", _check_certificate(data)
    except _Verdict as v:
        return v.word, str(v)
    except MemoryError:
        return "UNSUPPORTED", "out of memory"
    except RecursionError:
        return "UNSUPPORTED", "recursion limit exceeded"
    except Exception as exc:  # a bug in this verifier: decline, never grade
        return "PRECONDITION", f"internal failure: {type(exc).__name__}: {exc}"


def main(argv):
    if len(argv) != 1:
        print("UNSUPPORTED usage: python3 amecert.py FILE.cert")
        return _EXIT["UNSUPPORTED"]
    try:
        with open(argv[0], "rb") as stream:
            data = stream.read(_MAX_FILE_BYTES + 1)
    except (OSError, MemoryError) as exc:
        print(f"UNSUPPORTED cannot read certificate: {exc}")
        return _EXIT["UNSUPPORTED"]
    word, detail = verify(data)
    print(word, detail)
    return _EXIT[word]


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
