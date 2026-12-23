# One real reading of a character row

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For a Dirichlet character of positive modulus measure
$$
 R_\chi(t)=\Re\sum_{j\ge1}\chi(j)t^j.
$$
Let $0<t=a/b<1$ be rational in lowest terms. If **$b\ge3$ or both
moduli are even**, then
$$
 R_\chi(t)=R_\psi(t)\quad\Longleftrightarrow\quad
 (\forall j,\ \chi(j)=\psi(j))\ \lor (\forall j,\ \chi(j)=\overline{\psi(j)}).
$$
The choice of conjugation is global. The moduli may differ.
[Lean](../../TDCSG/Continuation/RealThermal.lean) proves this for
the series and the finite thermal kernel in
`RealThermal.series_eq_iff` and `RealThermal.kernel_eq_iff`.

**One half.** At $t=1/2$ the same equivalence holds for arbitrary
positive moduli if each row takes its nonzero values in the fourth
or the sixth roots of unity. Choose the alphabet separately for each
row. [Half.series_eq_iff](../../TDCSG/Continuation/HalfCertificate.lean)
uses the original reading with every positive index present. For levels
above one with at least one nonzero value at two, the
[finite search](../../TDCSG/Continuation/HalfCertificateSound.lean)
and the carry constraints force agreement of the first six real traces.
[Multiplication by two and three](../../TDCSG/Continuation/HalfCertificateRigidity.lean)
then excludes a first later disagreement. This recovers the row up to
conjugation, without identifying a particular presentation by a modulus.
The proof treats level one separately and uses the even-modulus
theorem when both rows vanish at two.

For unrestricted twelfth roots the [opposite-parity experiment](../../TDCSG/Continuation/HalfCertificateCount.lean)
excludes simultaneous zeros at two. It counts 512 surviving ordered
prime assignments through term 23 and zero through term 24.
These are computed counts. The [twelfth-root proof](holonomy-twelfth-carry.md)
establishes the recovery theorem for that alphabet. For unrestricted
characters at one half the [norm estimate](holonomy-reading-norm.md)
separates unequal readings. The [full trace theorem](holonomy-full-trace.md)
classifies every tie up to global conjugation.

A separate gate retaining just the odd $j$ with the same
weights recovers the odd row at *every* rational setting
(`gated_eq_iff`). For two odd moduli it recovers the entire row
(`gated_odd_iff`). With unknown modulus parity it cannot distinguish
the principal rows modulo one and two.

## Where to check the proof

* The [complex reading](holonomy-rational-row.md) uses a digit
  difference bounded by two. Taking twice the real part raises the
  bound to four, so denominator divisibility alone fails at four.
  [Integral carries](../../TDCSG/Continuation/RealThermalCarry.lean)
  use both endpoints of the vanishing block.
* [Reflection](../../TDCSG/Continuation/RealThermalRows.lean)
  leaves two exceptional mixed-sign cases.
  At [three quarters](../../TDCSG/Continuation/RealThermalThree.lean),
  squaring at four forces the third carry to be divisible by three
  and all its conjugates to have modulus at most $8/3$. At
  [one quarter](../../TDCSG/Continuation/RealThermalFour.lean)
  two nonzero carries cannot occur two places apart.
* [Odd indices](../../TDCSG/Continuation/RealThermalOdd.lean)
  turn one half into one quarter. Besides the digit and reflection
  laws, the proof uses only $9=3^2$, $27=3^3$ and $15=3\cdot5$.
  The cube rules out a missing value at three.
  [Product comparisons](../../TDCSG/Continuation/RealThermalBlock.lean)
  force a single orientation, including where the real trace vanishes.

## Replay and limits

Run the [tests](../../scripts/continuation/RealThermal.lean) from the repository root.

```sh
lake build TDCSG.Continuation.RealThermal
lake env lean scripts/continuation/RealThermal.lean
```

The quartic character modulo five taking $2$ to $i$ gives the gated
value $170/341$ at one half. Its lift modulo ten and the conjugate
lift disagree at three but have equal real readings. The tests
also compare the quartic with the principal character at both
quarter settings. The axiom checks report only `propext`,
`Classical.choice` and `Quot.sound`.

[Chidambaram, Mináč, Nguyen and Tân](https://people.math.wisc.edu/~chidambaram3/papers/FeketePolynomials.pdf)
study period polynomials for principal characters. Here the test
concerns a difference of two real traces. The weights in a
[Dirichlet series](https://dlmf.nist.gov/25.15) are $j^{-s}$.
This exact inverse gives no uniform noise margin. A next test is
to bound the separation of distinct conjugate pairs at fixed level.
