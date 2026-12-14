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

**One half.** The ungated theorem here requires even moduli at
$t=1/2$. A separate gate retaining just the odd $j$ with the same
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

Run the [tests](../../scripts/RealThermal.lean) from the repository root.

```sh
lake build TDCSG.Continuation.RealThermal
lake env lean scripts/RealThermal.lean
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
