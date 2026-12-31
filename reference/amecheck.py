"""Small-input AMECERT comparison program using dense integer polynomials.

Usage: python3 reference/amecheck.py FILE.cert
Exits 0 for PASS, 1 for FAIL or REJECT, 2 for UNSUPPORTED,
and 3 if arithmetic preconditions could not be established.
"""
import hashlib
import sys
from math import gcd, prod
from itertools import combinations

# ---------- number theory ----------
def factorize(m):
    fs, d = {}, 2
    while d * d <= m:
        while m % d == 0:
            fs[d] = fs.get(d, 0) + 1
            m //= d
        d += 1
    if m > 1:
        fs[m] = fs.get(m, 0) + 1
    return fs

def divisors(m):
    return [d for d in range(1, m + 1) if m % d == 0]

def primroot(p):
    qs = list(factorize(p - 1))
    g = 2
    while g < p:
        if all(pow(g, (p - 1) // q, p) != 1 for q in qs):
            return g
        g += 1
    precond("no generator for prime modulus")

# ---------- integer polynomials (coefficient lists, low degree first) ----------
def polydiv_exact(a, b):          # b monic; raises if division is not exact
    a = a[:]
    db = len(b) - 1
    q = [0] * (len(a) - db)
    for i in range(len(q) - 1, -1, -1):
        c = a[i + db]
        if c:
            q[i] = c
            for j in range(db + 1):
                a[i + j] -= c * b[j]
    if any(a):
        raise ArithmeticError("non-exact division")
    return q

def polymod(a, b):                # remainder of a mod monic b
    a = a[:]
    db = len(b) - 1
    for i in range(len(a) - 1, db - 1, -1):
        c = a[i]
        if c:
            a[i] = 0
            for j in range(db):
                a[i - db + j] -= c * b[j]
    return a[:db]

def cyclotomic(m):                # Phi_m by the divisor chain
    ph = {}
    try:
        for d in divisors(m):
            p = [-1] + [0] * (d - 1) + [1]
            for e in divisors(d):
                if e < d:
                    p = polydiv_exact(p, ph[e])
            ph[d] = p
    except ArithmeticError:
        precond("internal: cyclotomic divisor-chain division not exact")
    return ph[m]

# ---------- Z[zeta_m] represented as length-m integer vectors in Z[x]/(x^m-1) ----------
def cmul(u, v, m):
    w = [0] * m
    for i, a in enumerate(u):
        if a:
            for j, b in enumerate(v):
                if b:
                    w[(i + j) % m] += a * b
    return w

def cconj(u):                     # zeta -> zeta^-1
    return [u[0]] + u[:0:-1]

def csub(u, v):
    return [a - b for a, b in zip(u, v)]

def cadd_into(acc, u):
    for i, a in enumerate(u):
        if a:
            acc[i] += a

def is_zero(u, Phi):              # u == 0 in Z[zeta_m]?
    if not any(u):
        return True
    return not any(polymod(u, Phi))

def reduction_norm(m, Phi):
    """Exact ||M||_inf of reduction mod Phi_m on length-m coefficient vectors.

    Column j of M is x^j mod Phi_m; the norm is the max absolute row sum and
    is the exact worst-case coefficient growth of the reduction.  Iterated by
    multiply-by-x over exact Python integers. Check the last column by
    taking one more step and verifying x^m = 1.
    """
    phi = len(Phi) - 1
    rowsum = [1] * phi                    # columns j < phi are e_j
    r = [-c for c in Phi[:phi]]           # x^phi mod Phi_m (Phi_m monic)
    for _j in range(phi, m):
        for i, c in enumerate(r):
            if c:
                rowsum[i] += abs(c)
        top = r[-1]
        r = [0] + r[:-1]
        if top:
            for i in range(phi):
                r[i] -= top * Phi[i]
    if r != [1] + [0] * (phi - 1):
        precond("internal: x^m mod Phi_m != 1 in the reduction-norm iteration")
    mnorm = max(rowsum)
    if mnorm > (1 + max(abs(c) for c in Phi)) ** (m - phi):
        precond("internal: exact reduction norm exceeds the L1 bound")
    return mnorm

# ---------- strict parse (grammar IS the canonical form) ----------
def INT_OK(s):
    # Permit one minus sign, no leading zeros.
    if s == "0":
        return True
    body = s[1:] if s.startswith("-") else s
    return bool(body) and body.isascii() and body.isdigit() and body[0] != "0"
def UINT_OK(s):
    return s.isdigit() and (s == "0" or s[0] != "0")

def reject(msg):
    print("REJECT: " + msg)
    sys.exit(1)

def precond(msg):
    # A precondition violation is not a verdict about the state: the verifier
    # declines an opinion, with a status distinct from FAIL/REJECT.
    print("PRECONDITION: " + msg)
    sys.exit(3)

def unsupported(msg):
    print("UNSUPPORTED: " + msg)
    sys.exit(2)

def parse(path):
    try:
        with open(path, "rb") as stream:
            data = stream.read((1 << 20) + 1)
        if len(data) > (1 << 20):
            unsupported("comparison file exceeds 1 MiB")
    except OSError as exc:
        unsupported("cannot open file: %s" % exc)
    if not data or b"\r" in data or b"\t" in data or not data.endswith(b"\n"):
        reject("file must be LF-terminated ASCII with no CR/TAB")
    try:
        text = data.decode("ascii")
    except UnicodeDecodeError:
        reject("non-ASCII byte")
    lines = text.split("\n")[:-1]
    if len(lines) < 6:
        reject("truncated header")
    toks = []
    for ln in lines:
        t = ln.split(" ")
        if "" in t:
            reject("double/leading/trailing space")
        if any(len(v) > 63 for v in t):
            unsupported("comparison token exceeds 63 bytes")
        toks.append(t)
    if toks[0] != ["AMECERT", "1"]:
        reject("bad magic/version line")
    # claim
    if toks[1][:1] != ["claim"]:
        reject("expected claim line")
    if toks[1][1:] == ["ame"]:
        claim = ("ame", None)
    elif len(toks[1]) == 3 and toks[1][1] == "uniform" and UINT_OK(toks[1][2]):
        claim = ("uniform", int(toks[1][2]))
    else:
        reject("bad claim")
    # dims
    if toks[2][:1] != ["dims"] or len(toks[2]) < 3:
        reject("need dims with n>=2")
    if not all(UINT_OK(x) for x in toks[2][1:]):
        reject("bad dims token")
    dims = [int(x) for x in toks[2][1:]]
    if any(d < 2 for d in dims):
        reject("dims must be >= 2")
    n = len(dims)
    if n > 12:
        unsupported("comparison limited to 12 sites")
    k = n // 2 if claim[0] == "ame" else claim[1]
    if not (1 <= k <= n // 2):
        reject("claim k out of range")
    # R7: uniform is legal only for
    # k < floor(n/2); k == floor(n/2) IS ame and must be spelled ame
    if claim[0] == "uniform" and k == n // 2:
        reject("uniform claim with k == floor(n/2): use claim ame")
    # field
    if toks[3][:2] != ["field", "cyclotomic"] or len(toks[3]) != 3 or not UINT_OK(toks[3][2]):
        reject("bad field line")
    m = int(toks[3][2])
    if not (m == 1 or (m >= 3 and m % 4 != 2)):
        reject("m must be 1 or >=3 with m % 4 != 2")
    if m > 4096:
        unsupported("m exceeds 4096")
    phi = prod(p ** (e - 1) * (p - 1) for p, e in factorize(m).items()) if m > 1 else 1
    # terms
    if toks[4][:1] != ["terms"] or len(toks[4]) != 2 or not UINT_OK(toks[4][1]):
        reject("bad terms line")
    s = int(toks[4][1])
    if s < 1 or len(lines) != 5 + s:
        reject("terms count does not match entry lines")
    if m * s > (1 << 20):
        unsupported("comparison vector storage exceeds limit")
    # entries
    entries = []          # (idx tuple, [(e,c),...])
    prev = None
    for t in toks[5:]:
        if len(t) < n + 1:
            reject("short entry line")
        if not all(UINT_OK(x) for x in t[:n]):
            reject("bad index token")
        idx = tuple(int(x) for x in t[:n])
        if any(not (0 <= idx[j] < dims[j]) for j in range(n)):
            reject("index out of range")
        if prev is not None and idx <= prev:
            reject("entry indices must be strictly ascending")
        prev = idx
        pairs = []
        laste = -1
        for pt in t[n:]:
            if ":" not in pt:
                reject("bad pair token")
            es, cs = pt.split(":", 1)
            if not UINT_OK(es) or not INT_OK(cs) or cs == "0":
                reject("bad exponent/coefficient")
            e, c = int(es), int(cs)
            if not (laste < e < phi):
                reject("exponents must be ascending and < phi(m)")
            laste = e
            pairs.append((e, c))
        entries.append((idx, pairs))
    # canonicality: pivot and content
    p0 = entries[0][1]
    if len(p0) != 1 or p0[0][0] != 0 or p0[0][1] <= 0:
        reject("first amplitude must be a positive rational integer (pivot rule)")
    g = 0
    for _, pairs in entries:
        for _, c in pairs:
            g = gcd(g, abs(c))
    if g != 1:
        reject("content of coefficient vector must be 1")
    return data, claim, dims, n, k, m, phi, entries

# ---------- minimal-conductor (descent) check ----------
def crt_gen(m, p):                # generator(s) of {t in (Z/m)* : t = 1 mod m/p}
    if p == 2:
        return [1 + m // 2]       # grammar guarantees 4 | m when m is even
    if m % (p * p) == 0:
        return [1 + m // p]
    mp = m // p
    g = primroot(p)
    t = (1 + mp * (((g - 1) * pow(mp, -1, p)) % p)) % m
    return [t]

def check_minimal(vecs, m, Phi):
    for p in factorize(m):
        for t in crt_gen(m, p):
            fixed = True
            for v in vecs:
                w = [0] * m
                for j, c in enumerate(v):
                    if c:
                        w[(j * t) % m] += c
                if not is_zero(csub(w, v), Phi):
                    fixed = False
                    break
            if fixed:
                reject("m is not minimal: entries lie in a proper cyclotomic subfield (p=%d)" % p)

# ---------- the claim check ----------
def required_subsets(dims, k):
    n = len(dims)
    N = prod(dims)
    F = set()
    for size in range(1, k + 1):
        for S in combinations(range(n), size):
            dS = prod(dims[j] for j in S)
            if dS * dS <= N:          # dS <= dSc  <=>  dS^2 <= N
                F.add(frozenset(S))
    maximal = [S for S in F if not any(S < T for T in F)]
    req, kept = [], set()
    for S in sorted(maximal, key=sorted):
        dS = prod(dims[j] for j in S)
        Sc = frozenset(range(n)) - S
        if dS * dS == N and Sc in kept:
            continue
        kept.add(S)
        req.append(sorted(S))
    return req

def check_claim(entries_v, dims, k, m, Phi):
    n = len(dims)
    Q = [0] * m
    for idx, v in entries_v.items():
        cadd_into(Q, cmul(v, cconj(v), m))
    for S in required_subsets(dims, k):
        Sc = [j for j in range(n) if j not in S]
        DS = prod(dims[j] for j in S)
        buckets = {}
        for idx, v in entries_v.items():
            buckets.setdefault(tuple(idx[j] for j in Sc), []).append(
                (tuple(idx[j] for j in S), v))
        rho = {}
        for items in buckets.values():
            for i in range(len(items)):
                a, va = items[i]
                for j2 in range(len(items)):
                    b, vb = items[j2]
                    if a <= b:
                        acc = rho.get((a, b))
                        if acc is None:
                            acc = rho[(a, b)] = [0] * m
                        cadd_into(acc, cmul(va, cconj(vb), m))
        diag = [w for (a, b), w in rho.items() if a == b]
        if len(diag) != DS:
            return "subset %s: some diagonal of the marginal is zero" % S
        for (a, b), w in rho.items():
            if a != b and not is_zero(w, Phi):
                return "subset %s: off-diagonal (%s,%s) of marginal is nonzero" % (S, a, b)
        d0 = diag[0]
        for w in diag[1:]:
            if not is_zero(csub(w, d0), Phi):
                return "subset %s: marginal diagonal not constant" % S
        if not is_zero(csub([DS * x for x in d0], Q), Phi):
            precond("subset %s: marginal trace inconsistent with <v|v>" % S)
    return None

# ---------- main ----------
def main():
    if len(sys.argv) != 2:
        unsupported("usage: amecheck.py CERTFILE")
    data, claim, dims, n, k, m, phi, entries = parse(sys.argv[1])
    emax = 0
    eminpos = None
    for _idx, pairs in entries:
        for e, _c in pairs:
            if e > emax:
                emax = e
            if e > 0 and (eminpos is None or e < eminpos):
                eminpos = e
    foldD = emax + (m - eminpos if eminpos is not None else 0)
    fold = foldD // m + 1     # == ceil((foldD+1)/m); max deg of any v_a*conj(v_b)
    if fold > 2:
        precond("internal: product degree bound exceeded")
    Phi = cyclotomic(m)
    # Check the constructed polynomial before testing zero in the ring.
    if Phi[-1] != 1 or len(Phi) - 1 != phi:
        precond("Phi_m is not monic of degree phi(m)")
    if any(polymod([-1] + [0] * (m - 1) + [1], Phi)):
        precond("Phi_m does not divide x^m - 1")
    vecs = []
    entries_v = {}
    for idx, pairs in entries:
        v = [0] * m
        for e, c in pairs:
            v[e] = c
        vecs.append(v)
        entries_v[idx] = v
    check_minimal(vecs, m, Phi)
    err = check_claim(entries_v, dims, k, m, Phi)
    if err:
        print("FAIL: " + err)
        sys.exit(1)
    Q = [0] * m
    for v in entries_v.values():
        cadd_into(Q, cmul(v, cconj(v), m))
    Qr = polymod(Q, Phi)
    mnorm = reduction_norm(m, Phi)
    print("PASS claim=%s dims=%s m=%d terms=%d fold=%d mnorm=%d" % (
        claim[0] if claim[0] == "ame" else "uniform-%d" % k, dims, m, len(entries), fold, mnorm))
    print("norm2 = %s (coeffs of 1,zeta,...,zeta^%d)" % (Qr, phi - 1))
    print("sha256 = %s" % hashlib.sha256(data).hexdigest())

if __name__ == "__main__":
    try:
        main()
    except MemoryError:
        unsupported("out of memory")
