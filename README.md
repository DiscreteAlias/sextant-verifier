# Sextant

**What changes when someone makes a stronger claim about the same quantum state?**

Give Sextant the amplitudes of a pure state and a claim about its entanglement.
It computes the required reduced density matrices from scratch, using exact
arithmetic. A false claim and an invalid certificate get different verdicts.

## Try it in one command

From the repository root, run this with Python 3.12 or 3.13. The demo uses
the standard library and works offline.

```sh
python3 demo.py
```

The [demo](demo.py) changes one line of a [seven-line certificate](examples/ghz4.cert).
The four qubits are always in the same GHZ state, $(|0000\rangle + |1111\rangle)/\sqrt{2}$.

| Claim line | Verdict | What happened |
| --- | --- | --- |
| `claim uniform 1` | **PASS** | Each single qubit is maximally mixed. |
| `claim ame` | **FAIL** | A pair of qubits has support on just two of its four basis values. |
| `claim uniform 2` | **REJECT** | For four parties the format requires `ame` at strength two. Parsing stops before the mathematical check. |

You can check the first two answers by hand. Trace out any three qubits. The
remaining one has equal weights on 0 and 1, with no cross terms because the
discarded strings are orthogonal. Keep two qubits instead. Their normalized
diagonal is $(1/2,0,0,1/2)$. A maximally mixed pair would give $1/4$ in all four
positions. This refutes the [stronger claim](examples/ghz4-ame.cert) for this state.

The distinction matters in automated research. A failed claim gives evidence
about a candidate. A rejected file calls for an encoding fix. A computation
that ran out of resources leaves the question open.

## Check a positive result

[Four qutrits](examples/four-qutrits.cert) give a case where **every pair**
really is maximally mixed. Each qutrit has three possible values. The file
has just nine terms, one for each choice of $a,b$ modulo three.

$$
\frac{1}{3}\sum_{a,b=0}^{2}|a,b,a+b,a+2b\rangle
$$

Any two of the four positions determine $a,b$ uniquely. So each pair takes
all nine values once, and the complementary pair does too. Tracing out the
complement leaves no off-diagonal entries. The nine diagonal entries are
equal. The checker needs only three partitions because each splits the state
into two equal halves.

```sh
python3 amecert.py examples/four-qutrits.cert
```

Expect `PASS` and `3 required subsets maximally mixed`. The SHA-256 digest
identifies the bytes you checked. The input contains no precomputed marginals.

## Look inside

- [amecert.py](amecert.py) is the main checker. It packs integer polynomials
  into large integers and reduces the results modulo a cyclotomic polynomial.
- [FORMAT.md](FORMAT.md) specifies the file, the subsystem rule for unequal
  dimensions, the exact arithmetic and the meaning of each verdict.
- [Examples](examples/README.md) explains all six files, including a cancellation
  that uses complex phases. [tests/cases.py](tests/cases.py) constructs them
  from their formulas.

Only `PASS` verifies a claim. `FAIL` and `REJECT` both exit with code 1.
`UNSUPPORTED` (2) and `PRECONDITION` (3) withhold a verdict. Python callers
can inspect the status without parsing the diagnostic.

```python
from pathlib import Path
from amecert import verify

status, detail = verify(Path("examples/fourier3.cert").read_bytes())
print(status, detail)
```

## Test the verifier

```sh
python3 -m unittest discover -s tests -v
python3 crosscheck.py
```

The first command requires only Python. One test checks all 156 two-qubit
states with entries from $\{0,1,-1,i,-i\}$ up to a common phase, omitting
the zero vector. It predicts the answer directly from row lengths and
phase cancellation.

The second command also needs GCC with 128-bit integer support. It builds
the [C checker](reference/amecheck.c) in a temporary directory and runs it
alongside the main checker and a [second Python program](reference/amecheck.py)
that works with explicit coefficient lists. Each program must produce the
expected verdict and exit code on 47 cases, including an incorrect phase,
a near miss with 18-digit coefficients and malformed files.

All three implementations share the same specification and project history.
Agreement is regression evidence. Shared mistakes remain possible.

## Origin and scope

Julian Miller developed the original checker in August 2026 as part of
Sextant, a Lunars Research project. This standalone edition was prepared in
December 2026 with AI assistance. Its Git history begins with the extraction.
The original research workspace is separate.

The examples illustrate verification of known constructions. This project
makes no discovery or peer-review claim. It checks a supplied mathematical
state. It cannot establish how a device was prepared, the novelty of a
construction or whether a different state with the requested property exists.

## License

[Apache License 2.0](LICENSE)
