/* amecheck.c - modular comparison verifier for AMECERT v1 certificates.
 *
 * Requires GCC with 128-bit integers. See ../README.md for usage.
 * Exit: 0 PASS, 1 FAIL/REJECT, 2 UNSUPPORTED (implementation limit hit),
 *       3 PRECONDITION (a hypothesis the PASS direction relies on could not
 *       be established at runtime; the verifier declines an opinion).
 *
 * Strategy: evaluate amplitudes modulo one or more 62-bit primes
 * p = 1 (mod m), with Z[zeta_m] elements represented by their evaluations
 * at every primitive m-th root of unity mod p.  A tested quantity is an
 * element a of Z[x]/(x^m-1) whose integer coefficients are bounded by B
 * (derived from the parsed coefficients and term count).  Reduction mod Phi_m is
 * a linear map on length-m coefficient vectors; its matrix M has columns
 * x^j mod Phi_m, so if rem = a mod Phi_m over Z then |rem coeffs| <=
 * B*normM, where normM = ||M||_inf (the maximum absolute row sum) is
 * computed exactly at runtime and is the exact worst case (attained by a
 * sign-pattern input).  normM can never exceed the bound
 * (1+||Phi_m||)^(m-phi); that inequality is tripwired at runtime rather
 * than assumed.  rem has degree < phi(m) and vanishing at all phi(m)
 * primitive roots mod p forces rem = 0 mod p coefficientwise; if
 * prod(p) > 2*B*normM this forces rem = 0 over Z, i.e. a = 0 in Z[zeta_m].
 * A nonzero evaluation mod any single prime proves a != 0.  So PASS and
 * FAIL are both exact; no floating point anywhere.
 *
 * Conventions: PASS-side hypotheses are established at runtime
 * by these checks. P1: the chosen primes are re-verified prime, pairwise
 * distinct, each = 1 (mod m), and sum(bitlen(p)-1) over the actual array
 * covers bitsBp -- a valid bound on the CRT modulus ONLY jointly with
 * distinctness (duplicates degrade the modulus to the product of distinct
 * primes).  P2: phi(m) candidate roots exist and deg Phi_m == phi(m).
 * P3, per prime: the rpow table is integrity-checked cell by cell, the
 * base satisfies r^m = 1 (exponent folding is a
 * ring hom through the BASE, so per-root checks alone do not suffice)
 * with order exactly m, and phipoly vanishes at all phi(m) pairwise-
 * distinct candidate roots (exhibiting EXACTLY phi(m) distinct roots and
 * pinning phipoly = Phi_m mod p).  A violated precondition NEVER yields
 * PASS: scanning continues, seeking an exact disproof -- a FAIL needs only
 * a per-prime-certified substrate (primeok) at the observation, because
 * evaluation factors through Z[x]/(Phi_m) -> F_p; distinctness, the
 * congruence and the product budget are PASS-only hypotheses.  If no valid
 * FAIL is found, exit 3.  Zero-certifications (PASS, and the descent's
 * "fixed => REJECT not minimal") are refused under any violated
 * precondition.  Violations of internal arithmetic invariants (messages
 * prefixed "internal:") exit 3 immediately: nothing such a build could
 * observe is trustworthy.  Genuine machine limits report UNSUPPORTED /
 * exit 2.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <limits.h>

typedef uint64_t u64; typedef int64_t i64; typedef unsigned __int128 u128;

static void die(int code, const char *tag, const char *msg) {
    printf("%s: %s\n", tag, msg); exit(code);
}
static void rej(const char *m) { die(1, "REJECT", m); }
static void unsup(const char *m) { die(2, "UNSUPPORTED", m); }
/* precondition machinery: precond_die() for trust-nothing failures (broken
 * internal arithmetic -- no observation is trustworthy, decline immediately);
 * precond() records an unestablished PASS-side hypothesis and lets the run
 * continue in FAIL-seeking mode (a valid exact disproof still outranks
 * declining; PASS is unreachable once precond_failed is set). */
static int precond_failed = 0;
static void precond_die(const char *m) { die(3, "PRECONDITION", m); }
static void precond(const char *m) { fprintf(stderr, "PRECONDITION: %s\n", m); precond_failed = 1; }
#define GG_BOUND 10000   /* base-search candidate cap; see the search comment */

/* Allocation limits carry no verdict about a claim. */
static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1);
    if (!p) unsup("out of memory");
    return p;
}
static void *xcalloc(size_t n, size_t sz) {
    void *p = calloc(n ? n : 1, sz ? sz : 1);
    if (!p) unsup("out of memory");
    return p;
}
static void *xrealloc(void *old, size_t n) {
    void *p = realloc(old, n ? n : 1);
    if (!p) unsup("out of memory");
    return p;
}

/* ---------- modular arithmetic ---------- */
static u64 mulmod(u64 a, u64 b, u64 p) { return (u64)((u128)a * b % p); }
static u64 powmod(u64 a, u64 e, u64 p) {
    u64 r = 1; a %= p;
    while (e) { if (e & 1) r = mulmod(r, a, p); a = mulmod(a, a, p); e >>= 1; }
    return r;
}
static int isprime(u64 n) {
    static const u64 bases[] = {2,3,5,7,11,13,17,19,23,29,31,37};
    if (n < 2) return 0;
    for (int i = 0; i < 12; i++) { if (n == bases[i]) return 1; if (n % bases[i] == 0) return 0; }
    u64 d = n - 1; int s = 0;
    while (!(d & 1)) { d >>= 1; s++; }
    for (int i = 0; i < 12; i++) {
        u64 x = powmod(bases[i], d, n);
        if (x == 1 || x == n - 1) continue;
        int ok = 0;
        for (int r = 1; r < s; r++) { x = mulmod(x, x, n); if (x == n - 1) { ok = 1; break; } }
        if (!ok) return 0;
    }
    return 1;
}

/* ---------- small number theory ---------- */
static int nfac; static u64 facp[16];
static void factorize(u64 m) {
    nfac = 0;
    for (u64 d = 2; d * d <= m; d++) while (m % d == 0) {
        if (!nfac || facp[nfac-1] != d) facp[nfac++] = d;
        m /= d;
    }
    if (m > 1) facp[nfac++] = m;
}
static u64 gcd64(u64 a, u64 b) { while (b) { u64 t = a % b; a = b; b = t; } return a; }

/* ---------- Phi_m over Z (small coefficients; checked) ---------- */
static i64 *phipoly; static int phideg; static u64 phinorm;
static void compute_phi(int m) {
    /* Divide by the already computed factors for every proper divisor. */
    i64 **tab = xcalloc(m + 1, sizeof(i64 *)); int *deg = xcalloc(m + 1, sizeof(int));
    for (int d = 1; d <= m; d++) {
        if (m % d) continue;
        i64 *p = xcalloc(d + 2, sizeof(i64));
        p[0] = -1; p[d] = 1; int dd = d;
        for (int e = 1; e < d; e++) if (d % e == 0) {
            /* divide p by tab[e] (monic), in place */
            i64 *q = xcalloc(dd - deg[e] + 1, sizeof(i64));
            for (int i = dd - deg[e]; i >= 0; i--) {
                i64 c = p[i + deg[e]];
                q[i] = c;
                if (c) for (int j = 0; j <= deg[e]; j++) {
                    i64 term;
                    if (__builtin_mul_overflow(c, tab[e][j], &term) ||
                        __builtin_sub_overflow(p[i + j], term, &p[i + j]) ||
                        p[i + j] == INT64_MIN)
                        unsup("cyclotomic coefficients exceed supported range");
                }
            }
            for (int i = 0; i <= dd; i++) if (p[i]) precond_die("internal: cyclotomic division not exact");
            free(p); p = q; dd -= deg[e];
        }
        tab[d] = p; deg[d] = dd;
    }
    phipoly = tab[m]; phideg = deg[m]; phinorm = 0;
    for (int i = 0; i <= phideg; i++) { u64 a = phipoly[i] < 0 ? -phipoly[i] : phipoly[i]; if (a > phinorm) phinorm = a; }
    for (int d = 1; d < m; d++) if (m % d == 0) free(tab[d]);
    free(tab); free(deg);
}

/* ---------- exact induced norm of reduction mod Phi_m ---------- */
/* Reduction mod Phi_m maps length-m coefficient vectors to length-phi ones;
 * column j of its matrix is x^j mod Phi_m, and the exact worst-case growth of
 * ||.||_inf under the map is the maximum absolute row sum ||M||_inf (attained
 * by the sign-pattern input of the maximal row).  Columns j < phi are e_j
 * (x^j already reduced), so the row sums start at 1; columns phi..m-1 are
 * iterated by multiply-by-x + monic reduction using phipoly.  Cost
 * O((m-phi)*phi), paid once before the prime budget.  All arithmetic is
 * overflow-checked and fails closed (UNSUPPORTED): measured norms are tiny
 * for every admissible m we have swept, but nothing here assumes that.
 * Postcondition: one step past j = m-1 the iterate equals x^m mod Phi_m = 1;
 * anything else means phipoly or this loop is broken (internal PRECONDITION, same
 * convention as the cyclotomic-division check in compute_phi). */
static u64 reduction_norm(int m, int phi) {
    u64 *rowsum = xmalloc(phi * sizeof(u64));
    i64 *r = xmalloc(phi * sizeof(i64));
    for (int i = 0; i < phi; i++) rowsum[i] = 1;
    for (int i = 0; i < phi; i++) r[i] = -phipoly[i];   /* r = x^phi mod Phi_m */
    for (int j = phi; j < m; j++) {
        for (int i = 0; i < phi; i++) {
            u64 a = r[i] < 0 ? ~(u64)r[i] + 1 : (u64)r[i];   /* |r[i]|, INT64_MIN-safe */
            if (__builtin_add_overflow(rowsum[i], a, &rowsum[i]))
                unsup("reduction-norm row sum exceeds 64 bits");
        }
        i64 top = r[phi - 1];
        for (int i = phi - 1; i > 0; i--) r[i] = r[i - 1];
        r[0] = 0;
        if (top) for (int i = 0; i < phi; i++) {
            i64 t;
            if (__builtin_mul_overflow(top, phipoly[i], &t) ||
                __builtin_sub_overflow(r[i], t, &r[i]))
                unsup("reduction-norm coefficient exceeds 63 bits");
        }
    }
    int ok = r[0] == 1;
    for (int i = 1; i < phi; i++) if (r[i]) ok = 0;
    if (!ok) precond_die("internal: x^m mod Phi_m != 1 in the reduction-norm iteration");
    u64 best = 0;
    for (int i = 0; i < phi; i++) if (rowsum[i] > best) best = rowsum[i];
    free(r); free(rowsum);
    return best;
}

/* ---------- strict parser ---------- */
static int n, m, phi, claim_ame, claim_k;
static int dims[12];
static long long S_terms;
static int nnz;                 /* == S_terms */
static uint8_t *eidx;           /* nnz * n party indices */
static int *poff, *pcnt;        /* pair ranges per entry */
static int *pe; static i64 *pc; /* exponents, coefficients */
static u64 Hmax;                /* max |coefficient| */
static int maxterms;            /* max pairs per entry */
static int emax;                /* max exponent across all pairs (0 if none) */
static int eminpos = -1;        /* min positive exponent across all pairs; -1 = none */

static const char *cur; static const char *end_;
static char tokbuf[64];
static int next_tok(int *lineend) {
    /* returns 1 if token read into tokbuf; sets flags for line boundaries; enforces single spaces */
    if (cur >= end_) return 0;
    int i = 0;
    while (cur < end_ && *cur != ' ' && *cur != '\n') {
        if ((unsigned char)*cur < 32 || (unsigned char)*cur > 126) rej("file must be LF-terminated ASCII with no CR/TAB");
        if (i >= 63) unsup("comparison token exceeds 63 bytes");
        tokbuf[i++] = *cur++;
    }
    if (i == 0) rej("double/leading/trailing space");
    tokbuf[i] = 0;
    if (cur >= end_) rej("file must end with LF");
    *lineend = (*cur == '\n');
    cur++;
    return 1;
}
static int uint_ok(const char *s) {
    if (!*s) return 0;
    if (s[0] == '0') return !s[1];
    for (const char *q = s; *q; q++) if (*q < '0' || *q > '9') return 0;
    return 1;
}
static i64 parse_i64(const char *s, int allowneg, const char *what) {
    int neg = 0; const char *q = s;
    if (*q == '-') { if (!allowneg) rej(what); neg = 1; q++; if (!*q || *q == '0') rej(what); }
    if (!uint_ok(q)) rej(what);
    if (strlen(q) > 18) unsup("integer exceeds 18 decimal digits (use amecert.py)");
    i64 v = 0;
    for (; *q; q++) v = v * 10 + (*q - '0');
    return neg ? -v : v;
}
static void parse(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) die(2, "UNSUPPORTED", "cannot open file");
    /* Require a seekable file and check its size before reading. */
    long sz = -1;
    if (fseek(f, 0, SEEK_END) == 0) sz = ftell(f);
    if (sz < 0 || fseek(f, 0, SEEK_SET) != 0)
        unsup("cannot determine file size (not a regular file?)");
    if (sz > (1L << 20)) unsup("comparison file exceeds 1 MiB");
    char *buf = xmalloc((size_t)sz + 1);
    if (fread(buf, 1, (size_t)sz, f) != (size_t)sz) unsup("short read");
    fclose(f); buf[sz] = 0;
    if (sz == 0 || buf[sz-1] != '\n') rej("file must be LF-terminated ASCII with no CR/TAB");
    cur = buf; end_ = buf + sz;
    int le;
    /* magic */
    if (!next_tok(&le)) rej("truncated header");
    if (strcmp(tokbuf, "AMECERT") || le) rej("bad magic/version line");
    if (!next_tok(&le)) rej("truncated header");
    if (strcmp(tokbuf, "1") || !le) rej("bad magic/version line");
    /* claim */
    if (!next_tok(&le)) rej("truncated header");
    if (strcmp(tokbuf, "claim")) rej("expected claim line");
    if (le) rej("bad claim");
    if (!next_tok(&le)) rej("truncated header");
    if (!strcmp(tokbuf, "ame")) { claim_ame = 1; if (!le) rej("bad claim"); }
    else if (!strcmp(tokbuf, "uniform")) {
        if (le) rej("bad claim");
        if (!next_tok(&le)) rej("truncated header");
        if (!le) rej("bad claim");
        i64 ck = parse_i64(tokbuf, 0, "bad claim k");
        /* Check the range before converting to a smaller integer. */
        if (ck < 1 || ck > INT_MAX) rej("claim k out of range");
        claim_k = (int)ck;
    } else rej("bad claim");
    /* dims */
    if (!next_tok(&le)) rej("truncated header");
    if (strcmp(tokbuf, "dims") || le) rej("need dims with n>=2");
    n = 0;
    do {
        if (!next_tok(&le)) rej("truncated header");
        i64 d = parse_i64(tokbuf, 0, "bad dims token");
        if (d < 2) rej("dims must be >= 2");
        if (d > 255) unsup("dims > 255");
        if (n >= 12) unsup("comparison limited to 12 sites");
        dims[n++] = (int)d;
    } while (!le);
    if (n < 2) rej("need dims with n>=2");
    if (claim_ame) claim_k = n / 2;
    if (claim_k < 1 || claim_k > n / 2) rej("claim k out of range");
    /* R7: at floor(n/2), the unique spelling is ame. */
    if (!claim_ame && claim_k == n / 2) rej("uniform claim with k == floor(n/2): use claim ame");
    /* field */
    if (!next_tok(&le)) rej("truncated header");
    if (strcmp(tokbuf, "field") || le) rej("bad field line");
    if (!next_tok(&le)) rej("truncated header");
    if (strcmp(tokbuf, "cyclotomic") || le) rej("bad field line");
    if (!next_tok(&le)) rej("truncated header");
    if (!le) rej("bad field line");
    i64 mm = parse_i64(tokbuf, 0, "bad field line");
    if (!(mm == 1 || (mm >= 3 && mm % 4 != 2))) rej("m must be 1 or >=3 with m % 4 != 2");
    if (mm > 4096) unsup("m exceeds 4096");
    m = (int)mm;
    phi = m; factorize(m);
    for (int i = 0; i < nfac; i++) phi = phi / facp[i] * (facp[i] - 1);
    /* terms */
    if (!next_tok(&le)) rej("truncated header");
    if (strcmp(tokbuf, "terms") || le) rej("bad terms line");
    if (!next_tok(&le)) rej("truncated header");
    if (!le) rej("bad terms line");
    S_terms = parse_i64(tokbuf, 0, "bad terms line");
    long long N = 1; for (int i = 0; i < n; i++) { N *= dims[i]; if (N > (1LL<<40)) unsup("state space too large"); }
    if (S_terms < 1 || S_terms > N) rej("terms count out of range");
    if (S_terms > (1LL << 20) / m) unsup("comparison vector storage exceeds limit");
    nnz = (int)S_terms;
    eidx = xmalloc((size_t)nnz * n);
    poff = xmalloc(nnz * sizeof(int)); pcnt = xmalloc(nnz * sizeof(int));
    int pcap = 1024, pn = 0;
    pe = xmalloc(pcap * sizeof(int)); pc = xmalloc(pcap * sizeof(i64));
    uint8_t *previdx = NULL;
    for (int t = 0; t < nnz; t++) {
        for (int j = 0; j < n; j++) {
            if (!next_tok(&le)) rej("terms count does not match entry lines");
            if (le) rej("short entry line");
            i64 v = parse_i64(tokbuf, 0, "bad index token");
            if (v >= dims[j]) rej("index out of range");
            eidx[(size_t)t * n + j] = (uint8_t)v;
        }
        if (previdx) {
            int c = memcmp(previdx, eidx + (size_t)t * n, n);
            if (c >= 0) rej("entry indices must be strictly ascending");
        }
        previdx = eidx + (size_t)t * n;
        poff[t] = pn; int laste = -1;
        for (;;) {
            if (!next_tok(&le)) rej("terms count does not match entry lines");
            char *col = strchr(tokbuf, ':');
            if (!col) rej("bad pair token");
            *col = 0;
            i64 e = parse_i64(tokbuf, 0, "bad exponent/coefficient");
            i64 c = parse_i64(col + 1, 1, "bad exponent/coefficient");
            if (c == 0) rej("bad exponent/coefficient");
            if (e <= laste || e >= phi) rej("exponents must be ascending and < phi(m)");
            laste = (int)e;
            if ((int)e > emax) emax = (int)e;
            if (e > 0 && (eminpos < 0 || (int)e < eminpos)) eminpos = (int)e;
            if (pn == pcap) {
                if (pcap > INT_MAX / 2) unsup("pair storage exceeds implementation limit");
                pcap *= 2;
                pe = xrealloc(pe, (size_t)pcap * sizeof(int));
                pc = xrealloc(pc, (size_t)pcap * sizeof(i64));
            }
            pe[pn] = (int)e; pc[pn++] = c;
            u64 a = c < 0 ? (u64)(-c) : (u64)c; if (a > Hmax) Hmax = a;
            if (le) break;
        }
        pcnt[t] = pn - poff[t];
        if (pcnt[t] > maxterms) maxterms = pcnt[t];
    }
    if (cur < end_) rej("trailing data after final entry");
    /* pivot + content */
    if (pcnt[0] != 1 || pe[poff[0]] != 0 || pc[poff[0]] <= 0)
        rej("first amplitude must be a positive rational integer (pivot rule)");
    u64 g = 0;
    for (int i = 0; i < pn; i++) { u64 a = pc[i] < 0 ? (u64)(-pc[i]) : (u64)pc[i]; g = gcd64(g, a); }
    if (g != 1) rej("content of coefficient vector must be 1");
    free(buf);
}

/* ---------- required subsets ---------- */
static int *reqS; static int nreq, reqcap;
static void required_subsets(void) {
    long long N = 1; for (int i = 0; i < n; i++) N *= dims[i];
    int top = 1 << n;
    char *inF = xcalloc(top, 1);
    for (int S = 1; S < top; S++) {
        if (__builtin_popcount(S) > claim_k) continue;
        long long dS = 1;
        for (int j = 0; j < n; j++) if (S >> j & 1) dS *= dims[j];
        /* u128: dS*dS overflows long long from dS ~ 2^32 (reachable inside the
         * N <= 2^40 cap with four ~255 dims), and signed overflow is UB that
         * silently corrupted the required-subset selection */
        if ((u128)dS * (u128)dS <= (u128)N) inF[S] = 1;
    }
    for (int S = 1; S < top; S++) {
        if (!inF[S]) continue;
        int maximal = 1;
        for (int b = 0; b < n && maximal; b++)
            if (!(S >> b & 1) && inF[S | (1 << b)]) maximal = 0;
        if (!maximal) continue;
        long long dS = 1;
        for (int j = 0; j < n; j++) if (S >> j & 1) dS *= dims[j];
        int comp = (top - 1) & ~S;
        if ((u128)dS * (u128)dS == (u128)N && !(S & 1) && __builtin_popcount(comp) <= claim_k && inF[comp]) continue;
        if (nreq == reqcap) {
            reqcap = reqcap ? reqcap * 2 : 1024;
            reqS = xrealloc(reqS, (size_t)reqcap * sizeof(int));
        }
        reqS[nreq++] = S;
    }
    free(inF);
}

/* ---------- verification ---------- */
static int exhaustive = 0, failures = 0;
static void fail(const char *fmt, int S) {
    printf("FAIL: subset mask %d: %s\n", S, fmt);
    failures++;
    if (!exhaustive) exit(1);
}

static u64 *g_sortkey;
static int cmp_key(const void *A, const void *B) {
    u64 a = g_sortkey[*(const int *)A], b = g_sortkey[*(const int *)B];
    return a < b ? -1 : a > b ? 1 : 0;
}
static int cmp_u64(const void *A, const void *B) {
    u64 a = *(const u64 *)A, b = *(const u64 *)B;
    return a < b ? -1 : a > b ? 1 : 0;
}

int main(int argc, char **argv) {
    const char *path = NULL;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--exhaustive")) exhaustive = 1;
        else if (!path) path = argv[i];
        else unsup("usage: amecheck [--exhaustive] CERT");
    }
    if (!path) unsup("usage: amecheck [--exhaustive] CERT");
    parse(path);
    int foldD = emax + (eminpos >= 0 ? m - eminpos : 0);  /* max deg of any v_a*conj(v_b) */
    int fold = foldD / m + 1;                             /* == ceil((foldD+1)/m) */
    if (fold > 2) precond_die("internal: product degree bound exceeded");
    compute_phi(m);
    u64 normM = reduction_norm(m, phi);   /* must run before the tripwire below: its
                                           * overflow unsup is what guarantees normM < 2^64 */
    /* Tripwire: the exact norm can never exceed the bound
     * (1+||Phi_m||)^(m-phi).  If it does, one of the two is computed wrong;
     * refuse loudly instead of trusting the smaller number.  The u64 product
     * saturates: saturation means L1cap >= 2^64 > normM, nothing to catch.
     * Exact integer arithmetic throughout. */
    u64 L1cap = 1; int L1sat = 0;
    for (int i = 0; i < m - phi && !L1sat; i++)
        if (__builtin_mul_overflow(L1cap, phinorm + 1, &L1cap)) L1sat = 1;
    if (!L1sat && normM > L1cap)
        precond_die("internal: exact reduction norm exceeds the L1 bound");
    /* ----- prime budget from the coefficient-height bound ----- */
    int bitsH = 64 - __builtin_clzll(Hmax | 1);
    int bitsS = 64 - __builtin_clzll((u64)nnz | 1);
    int bitsPhiTerms = 64 - __builtin_clzll((u64)(maxterms | 1));
    int bitsB = bitsPhiTerms + 2 * bitsH + bitsS + 3;
    /* B < 2^bitsB and normM <= 2^bitsM with bitsM = ceil(log2 normM), so every
     * tested quantity's reduced coefficients satisfy 2*B*normM < 2^bitsBp <=
     * prod(p) for np distinct primes above 2^61 each. */
    int bitsM = normM == 1 ? 0 : 64 - __builtin_clzll(normM - 1);
    long long bitsBp = bitsB + bitsM + 1;
    int np = (int)(bitsBp / 61 + 1);
    if (np > 24) unsup("required prime count too large");
    /* ----- find primes p = 1 mod m, p in (2^61, 2^62) ----- */
    u64 primes[24];
    u64 k0 = ((~0ULL >> 2)) / m;   /* 2^62-ish */
    int got = 0;
    for (u64 k = k0; got < np; k--) {
        u64 p = k * (u64)m + 1;
        if (p <= (1ULL << 61)) unsup("prime search exhausted");
        if (isprime(p)) primes[got++] = p;
    }
    /* ----- P1: establish the prime-set hypotheses on the ACTUAL array ----- */
    {
        long long sumbits = 0;
        for (int i = 0; i < np; i++) {
            u64 p = primes[i];
            if (!isprime(p)) precond("chosen modulus is not prime");
            if (p <= (1ULL << 61)) precond("prime at or below 2^61 (search invariant, additional check)");
            if (p % (u64)m != 1ULL % (u64)m) precond("prime is not congruent to 1 mod m");
            for (int j = 0; j < i; j++)
                if (primes[j] == p) precond("primes are not pairwise distinct");
            sumbits += 63 - __builtin_clzll(p);          /* bitlen(p) - 1 */
        }
        /* prod p > 2^sumbits >= 2^bitsBp >= 2*B*normM = the bound L from the
         * exact-norm ledger (odd primes make the first inequality strict).
         * The bit-sum bound on the CRT modulus is valid ONLY jointly with
         * pairwise distinctness: with duplicates the effective modulus is the
         * product of DISTINCT primes and the sum overcounts it. */
        if (sumbits < bitsBp) precond("product of primes does not exceed the coefficient bound L");
    }
    /* primitive m-th root list */
    int *primj = xmalloc(phi * sizeof(int)); int npj = 0;
    for (int j = 0; j < m; j++) if (m == 1 ? j == 0 : gcd64(j, m) == 1) primj[npj++] = j;
    int *jpos = xmalloc(m * sizeof(int));
    for (int j = 0; j < m; j++) jpos[j] = -1;
    for (int i = 0; i < npj; i++) jpos[primj[i]] = i;
    /* ----- P2: the root-index set and Phi_m have the expected sizes ----- */
    if (npj != phi) precond("primitive-residue count differs from phi(m)");
    if (phideg != phi) precond("deg Phi_m differs from phi(m)");
    /* per-prime evaluation tables */
    u64 **val = xmalloc(np * sizeof(u64 *));
    int primeok[24];   /* per-prime FAIL substrate: only primeok observations
                        * may certify anything (see header conventions) */
    for (int pi = 0; pi < np; pi++) {
        u64 p = primes[pi];
        u64 r = 1;
        if (m > 1) {
            /* Exhausting the search only prevents certification. */
            int found = 0;
            for (u64 gg = 2; gg < 2 + (u64)GG_BOUND; gg++) {
                r = powmod(gg, (p - 1) / m, p);
                if (r == 1) continue;
                int ok = 1;
                for (int i = 0; i < nfac; i++) if (powmod(r, m / facp[i], p) == 1) { ok = 0; break; }
                if (ok) { found = 1; break; }
            }
            if (!found) { precond("no order-m base found within the search bound"); r = 1; }
        }
        u64 *rpow = xmalloc(m * sizeof(u64));
        rpow[0] = 1;
        for (int i = 1; i < m; i++) rpow[i] = mulmod(rpow[i-1], r, p);
        /* ----- P3: certify this prime's whole evaluation substrate ----- */
        {
            u64 base = m > 1 ? rpow[1] : 1;
            int pok = isprime(p) ? 1 : 0;
            if (rpow[0] != 1) { precond("rpow table corrupt (rpow[0] != 1)"); pok = 0; }
            for (int i = 1; i < m; i++)
                if (rpow[i] != mulmod(rpow[i-1], base, p)) { precond("rpow table corrupt"); pok = 0; break; }
            /* base order: r^m == 1 is val folds
             * exponents j*e mod m through the BASE, so vanishing of Phi_m at
             * the individual roots does not by itself make the folded
             * evaluation a ring homomorphism. */
            if (mulmod(rpow[m-1], base, p) != 1) { precond("base does not satisfy r^m = 1"); pok = 0; }
            /* order exactly m (PASS-side: the phi candidate roots must be
             * primitive); free lookups into the certified table */
            for (int i = 0; i < nfac && m > 1; i++)
                if (rpow[m / facp[i]] == 1) { precond("base order is a proper divisor of m"); break; }
            /* root exhibition: phipoly (monic, degree phi by P2) vanishes at
             * all phi candidate roots, pairwise distinct -- a monic degree-phi
             * polynomial with phi distinct exhibited roots has EXACTLY phi
             * distinct roots.
             * This also pins phipoly = Phi_m mod p (no other monic divisor of
             * x^m - 1 vanishes at phi points of order m). */
            u64 *rootvals = xmalloc((size_t)npj * sizeof(u64));
            int horner_bad = 0;
            for (int ji = 0; ji < npj; ji++) {
                u64 x = rpow[primj[ji]];
                rootvals[ji] = x;
                u64 acc = 0;
                for (int i = phideg; i >= 0; i--) {
                    i64 c = phipoly[i] % (i64)p;
                    u64 cm = (u64)(c < 0 ? c + (i64)p : c);
                    acc = (mulmod(acc, x, p) + cm) % p;
                }
                if (acc != 0) { horner_bad = 1; pok = 0; }
            }
            if (horner_bad) precond("Phi_m does not vanish at every candidate root");
            qsort(rootvals, npj, sizeof(u64), cmp_u64);
            for (int ji = 1; ji < npj; ji++)
                if (rootvals[ji] == rootvals[ji-1]) { precond("candidate roots are not pairwise distinct"); break; }
            free(rootvals);
            primeok[pi] = pok;
        }
        val[pi] = xmalloc((size_t)nnz * npj * sizeof(u64));
        for (int t = 0; t < nnz; t++)
            for (int ji = 0; ji < npj; ji++) {
                u64 acc = 0; int j = primj[ji];
                for (int q = poff[t]; q < poff[t] + pcnt[t]; q++) {
                    u64 cm = (u64)((pc[q] % (i64)p + (i64)p) % (i64)p);
                    acc = (acc + mulmod(cm, rpow[(size_t)j * pe[q] % m], p)) % p;
                }
                val[pi][(size_t)t * npj + ji] = acc;
            }
        free(rpow);
    }
    /* ----- minimality (descent) ----- */
    for (int fi = 0; fi < nfac; fi++) {
        u64 pfac = facp[fi];
        u64 t;
        if (pfac == 2) t = 1 + m / 2;
        else if (m % (pfac * pfac) == 0) t = 1 + m / pfac;
        else {
            u64 mp = m / pfac, g = 2;
            for (;;g++) { /* primitive root mod pfac */
                factorize(pfac - 1);
                int ok = 1;
                for (int i = 0; i < nfac; i++) if (powmod(g, (pfac - 1) / facp[i], pfac) == 1) { ok = 0; break; }
                factorize(m);
                if (ok) break;
            }
            u64 inv = powmod(mp % pfac, pfac - 2, pfac);
            t = (1 + mp * ((g - 1) * inv % pfac)) % m;
        }
        int fixed = 1;
        for (int pi = 0; pi < np && fixed; pi++) {
            if (!primeok[pi]) continue;   /* only certified substrates observe */
            for (int tt = 0; tt < nnz && fixed; tt++)
                for (int ji = 0; ji < npj && fixed; ji++) {
                    int j2 = jpos[(size_t)primj[ji] * t % m];
                    if (val[pi][(size_t)tt * npj + ji] != val[pi][(size_t)tt * npj + j2]) fixed = 0;
                }
        }
        if (fixed) {
            if (!precond_failed) rej("m is not minimal: entries lie in a proper cyclotomic subfield");
            /* Under a violated precondition, "fixed" is a zero-certification
             * (sigma(v) - v == 0 needs the full modulus budget) and may not be
             * emitted.  Do NOT exit here either: an immediate refusal would
             * itself suppress a legitimate downstream FAIL -- keep scanning;
             * PASS and REJECT stay unreachable via precond_failed. */
            precond("cannot certify conductor minimality (descent inconclusive)");
        }
    }
    /* ----- claim ----- */
    required_subsets();
    int *order = xmalloc(nnz * sizeof(int));
    u64 *sortkey = xmalloc(nnz * sizeof(u64));
    for (int si = 0; si < nreq; si++) {
        int S = reqS[si];
        long long DS = 1, DC = 1;
        for (int j = 0; j < n; j++) (S >> j & 1) ? (DS *= dims[j]) : (DC *= dims[j]);
        if (DS > 4096) unsup("comparison marginal dimension exceeds 4096");
        for (int t = 0; t < nnz; t++) {
            u64 a = 0, c = 0;
            for (int j = 0; j < n; j++) {
                int x = eidx[(size_t)t * n + j];
                if (S >> j & 1) a = a * dims[j] + x; else c = c * dims[j] + x;
            }
            sortkey[t] = c * (u64)DS + a; order[t] = t;
        }
        g_sortkey = sortkey;
        qsort(order, nnz, sizeof(int), cmp_key);
        u64 *rho = xmalloc((size_t)DS * DS * sizeof(u64));
        for (int pi = 0; pi < np; pi++) {
            if (!primeok[pi]) continue;   /* uncertified substrate: its mismatches
                                           * prove nothing and its zeros certify
                                           * nothing; PASS is already refused */
            u64 p = primes[pi]; u64 *V = val[pi];
            for (int ji = 0; ji < npj; ji++) {
                int cji = jpos[(m - primj[ji]) % m];
                /* Q = <v|v> at this root */
                u64 Q = 0;
                for (int t = 0; t < nnz; t++)
                    Q = (Q + mulmod(V[(size_t)t * npj + ji], V[(size_t)t * npj + cji], p)) % p;
                memset(rho, 0, (size_t)DS * DS * sizeof(u64));
                for (int lo = 0; lo < nnz;) {
                    int hi = lo; u64 ck = sortkey[order[lo]] / DS;
                    while (hi < nnz && sortkey[order[hi]] / DS == ck) hi++;
                    for (int x = lo; x < hi; x++) {
                        int tx = order[x]; u64 ax = sortkey[tx] % DS;
                        u64 wx = V[(size_t)tx * npj + ji];
                        for (int y = lo; y < hi; y++) {
                            int ty = order[y]; u64 ay = sortkey[ty] % DS;
                            u64 wy = V[(size_t)ty * npj + cji];
                            u64 *cell = &rho[ax * DS + ay];
                            *cell = (*cell + mulmod(wx, wy, p)) % p;
                        }
                    }
                    lo = hi;
                }
                u64 d0 = rho[0];
                for (long long a = 0; a < DS; a++)
                    for (long long b = 0; b < DS; b++) {
                        u64 v = rho[a * DS + b];
                        if (a == b) { if (v != d0) { fail("marginal diagonal not constant", S); goto next_root; } }
                        else if (v) { fail("off-diagonal of marginal is nonzero", S); goto next_root; }
                    }
                if (mulmod(d0, (u64)(DS % (long long)p), p) != Q) { precond_die("internal: marginal trace inconsistent with <v|v>"); }
                next_root: ;
            }
        }
        free(rho);
    }
    if (failures) { printf("FAIL: %d subset checks failed\n", failures); return 1; }
    /* a valid FAIL above outranks declining (exact disproof); with no valid
     * FAIL and any hypothesis unestablished, refuse to certify -- exit 3 is
     * not a verdict about the state */
    if (precond_failed)
        die(3, "PRECONDITION", "refusing to certify: not all arithmetic hypotheses were established");
    printf("PASS claim=%s%d dims_n=%d m=%d terms=%d fold=%d mnorm=%llu primes=%d (deterministic: prod p > 2^%lld)\n",
           claim_ame ? "ame k=" : "uniform-", claim_k, n, m, nnz, fold,
           (unsigned long long)normM, np, bitsBp);
    return 0;
}
