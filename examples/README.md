# Example certificates

All six files are written from the formulas below. [The generator](../tests/cases.py)
uses no verifier code or external data. [The tests](../tests/test_amecert.py)
rebuild every file in memory and compare every byte. Normalizing constants
are omitted because the claim is invariant under a common nonzero factor.

| File | Unnormalized amplitudes | Expected |
| --- | --- | --- |
| [ghz4.cert](ghz4.cert) | Weight 1 on 0000 and 1111. Ask about individual qubits. | PASS |
| [ghz4-ame.cert](ghz4-ame.cert) | The same terms. Ask about pairs. | FAIL |
| [bell-i.cert](bell-i.cert) | Weight 1 on 00 and $i$ on 11. | PASS |
| [fourier3.cert](fourier3.cert) | At $(a,b)$ use $\omega^{ab}$ for $0\le a,b<3$ and $\omega=e^{2\pi i/3}$. | PASS |
| [four-qutrits.cert](four-qutrits.cert) | Weight 1 at $(a,b,a+b,a+2b)$ modulo 3. | PASS |
| [cycle5.cert](cycle5.cert) | At five bits $x$ use $(-1)^{\sum_j x_j x_{j+1}}$ with cyclic indexing. | PASS |

The [main demonstration](../README.md) works through the first two entries
and the four-qutrit example. The invalid third input in the demo is constructed
in memory by changing just the claim line.

## Why the phases matter

For the Bell pair, conjugation gives $i\overline{i}=1$. The two diagonal
weights agree. The two nonzero amplitudes use different values of the
discarded bit, so they never meet in an off-diagonal entry.

For the Fourier pair, each row has squared norm 3. Two distinct rows have
inner product $1+\omega+\omega^2=0$. The file encodes $\omega^2$ as
`0:-1 1:-1` because $\omega^2=-1-\omega$. The phase alone can break the
claim. In the tests, replacing one $\omega^2$ with $\omega$ leaves every
amplitude magnitude unchanged and produces a nonzero off-diagonal entry.

## A quick check for the five-cycle

Choose any two vertices of the cycle. Across the cut, the two binary
neighborhood vectors on the three discarded vertices are nonzero and
different. Adjacent chosen vertices each have a different outside neighbor.
Nonadjacent ones share one outside neighbor and each has another.

For two different assignments on the chosen vertices, the product of their
signs is therefore a constant sign times a nonconstant binary linear phase
on the discarded bits. Flipping a bit with nonzero coefficient pairs every
term with its negative. Each off-diagonal sum vanishes. Each diagonal has
eight unit contributions, so all ten pairs are maximally mixed.
