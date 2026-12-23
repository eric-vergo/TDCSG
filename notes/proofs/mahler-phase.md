# Which coefficients can a row of Mahler residues distinguish?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

At base 32 take the modes $1+5j$. The largest degree for which the samples
always recover the chain totals is **1 over the complex numbers, 3 over the
reals and 15 over the rationals**. At the next degree in each case even
the entire progression misses a nonzero chain. See
[the examples](../../scripts/continuation/MahlerPhase.lean) and the
[rational criterion](../../TDCSG/Continuation/MahlerUnion.lean).

## Exact criterion

Write $b=a^h$, $a\ge2$, $h>0$. Take a finite set of rows $(k,d)$ with
$k\ge0$, $d>0$. For each row put $g=\gcd(h,d)$ and require `Good`
for $a,d/g$. This excludes $a$ being a $q$th power for any prime
$q\mid d/g$. The lemma `exists_good_root` supplies a decomposition
valid for all strides.

For $p(0)=0$, $\deg p\le D$, use the following samples and chain totals.

$$
R_p(t)=\frac1{\log b}\sum_{n>0}p_n\exp(-2\pi i t\log n/\log b),
\qquad H_p(m)=\sum_{j\ge0}p_{mb^j}\quad(m>0,\ b\nmid m).
$$

On each row sample $t=k+dj$ for $0\le j<(h/g)(D-\lfloor D/a\rfloor)$.
Let $I$ be the union of the indices $k+dj\bmod h$ over one period
$0\le j<h/g$ of each row.

| Coefficients | Count $C$ |
|---|---|
| Complex | $\# I$ |
| Real | $\#(I\cup(-I))$ modulo $h$ |
| Rational | Sum of $\varphi(r)$ over distinct orders $r=h/\gcd(h,i)$ for $i\in I$ |

**The samples determine every $H_p(m)$ exactly when**
$$
h\le C \quad\text{or}\quad D<a^C.
$$
In [MahlerPhase](../../TDCSG/Continuation/MahlerPhase.lean), `complex_iff`
and `real_iff` give the vanishing tests and `total_eq_of_samples` compares
two inputs. The [sample definition](../../TDCSG/Continuation/MahlerPhaseBasic.lean)
extends the monomial residues linearly. On rational inputs `tests_rat_iff`
and `cancels_rat_iff` identify both tests with the original ones.

## Proof and obstruction

Let $\zeta=\exp(-2\pi i/h)$. Group the heads into blocks
$B_m(Y)=\sum_{i<h} H_p(ma^i)Y^i$ for $1\le m\le D$, $a\nmid m$.
Each fixed phase in a row gives a progression of length
$D-\lfloor D/a\rfloor$. Its exponential sum has known distinct nodes by
`Good`. [Lagrange interpolation](../../TDCSG/Continuation/MahlerPhaseKernel.lean)
therefore isolates each $B_m(\zeta^i)$ up to a nonzero factor. Compare
the unknown-node problem in [Batenkov and Yomdin, equation (1.1)](https://arxiv.org/pdf/1106.1137#page=1).

Real coefficients force conjugate zeros. Thus `tests_iff_dvd` says exactly
that every block of an invisible input is divisible by the product of
$Y-\zeta^i$ over the appropriate index set, and conversely. A nonzero
block of degree at least $C$ requires $C<h$ and $D\ge ma^C$. Conversely
lift the product by sending each $Y^i$ to $X^{a^i}$ linearly. If $C<h$,
the leading exponent $a^C<b$ starts a nonzero chain, and the samples
vanish on every row for all integer $j$. The
[construction](../../TDCSG/Continuation/MahlerPhaseBlind.lean)
has algebraic integer coefficients, real in the real case. Hence
`integral_iff` gives the same thresholds even under this restriction.

At base 16 the even modes together with $1\bmod4$ give $I=\{0,1,2\}$.
Negation adds 3. Real inputs are recoverable up to chain cancellation in
every degree and complex inputs first fail at degree 8. The test `mixed_total`
checks degree 16 with 16 even modes and eight modes congruent to one
modulo four, including the chain through 1 and 16.

The block lengths are sufficient. Minimal sample counts and noise tolerance
remain open here. The [algebraicity theorem for values](holonomy-mahler-value.md)
retains its rational coefficient and evaluation hypotheses.
