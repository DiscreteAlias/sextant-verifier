# AMECERT 1

A certificate gives one finite pure state, in a fixed order of parties and
local bases, and one claim about its reduced density matrices. The vector may
be unnormalized. The file contains everything needed to evaluate the claim.

## Worked file

The [phase Bell pair](examples/bell-i.cert) represents $|00\rangle+i|11\rangle$.

```text
AMECERT 1
claim ame
dims 2 2
field cyclotomic 4
terms 2
0 0 0:1
1 1 1:1
```

The first two numbers on each entry line give local basis indices.
Each `e:c` contributes $c\zeta_m^e$ to that entry, where
$\zeta_m=\exp(2\pi i/m)$. Here $\zeta_4=i$. Unlisted amplitudes are zero.

## Which marginals count

Let $n$ be the number of sites, $d_j$ their local dimensions and
$N=\prod_j d_j$. For a set of sites $S$, write $D_S=\prod_{j\in S}d_j$.
The claim `ame` (absolutely maximally entangled) sets $k=\lfloor n/2\rfloor$.
A weaker `uniform k` claim specifies a smaller positive integer.

**Unequal dimensions matter.** This format checks all nonempty subsets with
$|S|\le k$ and $D_S^2\le N$. The latter condition means the retained subsystem
fits inside its complement in dimension. For example, for dimensions 2 and 3,
`ame` checks the two-dimensional side only. Interpret results for mixed
dimensions using this convention.

The checker derives the eligible subsets itself. It suffices to check
inclusion-maximal ones, since further partial traces of a maximally mixed
state remain maximally mixed. If both a set and its complement qualify and
have equal dimension, checking either suffices. The two reduced states of a
pure state have the same nonzero spectrum. The main checker keeps the side
containing the first site in such a pair.

Group the terms by their complementary basis index $c$. Let $a,b$ index the
retained subsystem and let $v$ be the supplied vector. The exact target is

$$
R_S[a,b]=\sum_c v_{a,c}\overline{v_{b,c}}
          =\frac{\langle v,v\rangle}{D_S}\,\delta_{ab}.
$$

The checker tests zero off-diagonals (Z1) and equal diagonals (Z2).
After that, $D_S R_S[0,0]=\langle v,v\rangle$ must follow. Failure of this
redundant check (Z3) signals a computation problem. A failed mathematical
claim concerns this vector alone.

## Encoding rules

The R labels identify the corresponding diagnostics in [amecert.py](amecert.py).
All unsigned integers use decimal ASCII digits, with no leading zero except
for `0` itself. The order of the header lines is fixed.

| Rule | Requirement |
| --- | --- |
| R1–R3 | Printable ASCII and LF only. Exactly one space between tokens, no empty lines or surrounding spaces. End the last line with exactly one LF. No comments or extra data. |
| R4 | The first line is exactly `AMECERT 1`. |
| R5–R7 | Line two is `claim ame` or `claim uniform k`. Line three is `dims d1 ... dn`, with at least two dimensions, each at least 2. Use `uniform k` only for $1\le k<\lfloor n/2\rfloor$. |
| R8–R9 | Line four is `field cyclotomic m`. Use $m=1$ for rational entries, or $m\ge3$ with $m\not\equiv2\pmod4$. |
| R10 | Line five is `terms s`, with $s\ge1$ and exactly $s$ entry lines. |
| R11–R12 | Each entry starts with exactly $n$ zero-based indices in range. Tuples increase strictly in numeric lexicographic order. |
| R13–R14 | One or more `e:c` pairs follow. Exponents increase strictly from within $0\le e<\varphi(m)$, where $\varphi$ is Euler's totient. Each coefficient is a nonzero decimal integer, optionally prefixed by one minus sign. No plus sign or leading zero. |
| R15 | The first entry has one pair `0:c` with $c>0$. |
| R16 | The greatest common divisor of all absolute coefficients is 1. |
| R17 | The conductor must be minimal for the given amplitudes, as described below. |

### Checking the conductor

For every prime $p$ dividing $m$, at least one amplitude must lie outside
$\mathbb Q(\zeta_{m/p})$. The checker applies a generator of the automorphisms
$\zeta_m\mapsto\zeta_m^t$ fixing that subfield. The residues $t$ are units
modulo $m$ congruent to 1 modulo $m/p$. The main checker verifies its
generator's order and uses exact polynomial reduction to test invariance.
If every entry stays fixed for some $p$, the file uses a redundant field.
For example, using $m=8$ and exponent 2 to represent $i$ in the Bell example
violates R17. Use $m=4$ and exponent 1 instead.

## Arithmetic and checks

The main program constructs the cyclotomic polynomial $\Phi_m$ by factoring
$x^d-1$ successively over the divisors $d$ of $m$. It checks exact division
throughout (E3), monicity and degree $\varphi(m)$ (E1), and divisibility of
$x^m-1$ by the result (E2). Conjugation sends the exponent $e$ to $-e$ modulo
$m$. The program folds powers using $x^m=1$, then tests equality by taking
remainders modulo $\Phi_m$ over the integers.

The main checker packs polynomials into integer slots. Let $T$ be the largest
number of pairs in one amplitude, $H$ the largest absolute coefficient and
$s$ the term count. At a given power, a product contributes at most $T$
summands of size at most $H^2$. A marginal entry adds at most $s$ products.
The signed slots allow for the bound $2sTH^2$ and the checker tests the bound
while unpacking. Rows are packed separately from the polynomial coefficients.

The [Python comparison program](reference/amecheck.py) uses explicit lists.
The [C comparison program](reference/amecheck.c) evaluates at every primitive
$m$-th root modulo each of a set of distinct primes. A nonzero evaluation
disproves a zero identity. For the other direction, reduction modulo $\Phi_m$
gives a polynomial of degree below $\varphi(m)$. Its vanishing at all
$\varphi(m)$ distinct roots forces each coefficient to vanish modulo that
prime. The C checker bounds the reduced coefficient magnitudes using the
maximum absolute row sum of the reduction matrix. It requires the product
of the primes to exceed twice that bound before inferring integer zero.
There is no floating-point tolerance.

## Outcomes and limits

| Status | Exit | Meaning |
| --- | --- | --- |
| `PASS` | 0 | The supplied state met the stated condition. The digest covers the original bytes. |
| `FAIL` | 1 | The certificate is admissible and a required marginal violates the condition. |
| `REJECT` | 1 | The encoding or canonical form is invalid. No claim about the state follows. |
| `UNSUPPORTED` | 2 | Usage, input access or an implementation limit prevented a verdict. |
| `PRECONDITION` | 3 | The checker could not establish a required arithmetic condition or encountered an internal error. |

The main API is `verify(data: bytes) -> tuple[str, str]`. Use the first value
for program logic. The command line prints the status first. Coordinates in
a certificate start at zero. Site numbers in main-checker diagnostics start
at one. The Python comparison program uses zero-based sites and the C program
uses a bit mask.

The main checker limits files to 256 MiB, sites to 64, terms to $2^{22}$,
$m$ to 4096, enumerated subsets and individual marginal dimensions to
65,536 each. Decimal tokens permit at most 5,000 digits or the interpreter's
lower active limit. Packed amplitudes and a packed marginal each have a
separate $2^{33}$-bit size check. These estimates exclude Python object
overhead. Inputs within the limits may still be expensive.

The comparison programs target the small conformance cases. Both cap files
at 1 MiB, sites at 12, token lengths at 63 bytes, $m$ at 4096 and $ms$ at
$2^{20}$. C also limits integers to 18 digits, local dimensions to 255,
total dimension to $2^{40}$ and individual marginal dimensions to 4096.
Limits and the first reported error can differ between programs. Use the
main checker for the public CLI and API. A timeout or interrupted process
provides no verdict.
