# One rational value determines a Dirichlet coefficient row

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For a complex Dirichlet character $\chi$ of positive modulus, put
$$
 G_\chi(t)=\sum_{j\ge1}\chi(j)t^j,\qquad |t|<1.
$$
A character takes its values on the units modulo its modulus and
vanishes on the nonunits. At modulus one this gives the constant
sequence of ones.

**Theorem.** For each rational $0<t<1$ and any two such characters,
$$
 G_\chi(t)=G_\psi(t)
 \quad\Longleftrightarrow\quad
 \chi(j)=\psi(j)\ \text{for every natural number }j.
$$
The moduli may differ. At a fixed modulus this is injectivity on
characters. Across moduli the principal characters modulo two and
four give the same row. The principal characters modulo one and
two differ on every even integer. The variable here weights a
delay $j$ by $t^j$. A Dirichlet $L$-series weights it by $j^{-s}$,
and its values are outside this theorem.

The theorem, the extension to digit tables below and both real
counterexamples have Lean proofs. In
[RationalRow](../../TDCSG/Continuation/RationalRow.lean) the
declarations are `series_eq_iff`, `kernel_eq_iff`, `kernel_injective`
and `digit_kernel` in `TDCSG.Continuation.RationalRow`. The
[thermal series](../../TDCSG/Continuation/ThermalCoverSeries.lean)
theorem `ThermalCover.hasSum_kernel` supplies convergence to the
finite Fourier expression `kernel`. In particular equality of
the infinite sums never uses a convention for divergent series.

## Reduction to one block

Choose a common multiple $L\ge5$ of both moduli. For any periodic
table $x$ of period $L$, shifting its convergent sum by $L$ gives
$$
 (1-t^L)G_x(t)=t\sum_{j=1}^L x_j t^{j-1}.
$$
The identity `period_kernel` retains the term $x_L$ even at
modulus one. For the rows $x_j=\chi(j)$ and $y_j=\psi(j)$ put
$d_j=x_j-y_j$ and $s_j=x_j+y_j$. Equality implies
$\sum_{j=1}^L d_jt^{j-1}=0$. Equality of all coefficients of this
block then gives equality on every residue, including zero.

A **digit** here means zero or a root of unity. A character takes
digit values because the unit group is finite. Write $b\mid z$
if $z/b$ is integral over $\mathbb Z$. The
[digit estimates](holonomy-digit-norm.md) use the fact that a
nonzero algebraic integer has at least one conjugate of modulus
at least one.

Suppose $t=a/b$ is reduced. For a last nonzero difference $d_m$,
multiplying the truncated equation by $b^{m-1}$ gives
$b\mid a^{m-1}d_m$. Bézout gives $b\mid d_m$. At $b\ge3$ every
conjugate of $d_m/b$ has modulus at most $2/b<1$, a contradiction.
This proves separation even for arbitrary periodic digit tables.
[RationalRowBasic](../../TDCSG/Continuation/RationalRowBasic.lean)
proves `integral_last` for algebraic integer coefficients and
`block_rigid` for finite digit rows.

## Why a half also works

At $b=2$ different digits can be congruent. If $2\mid u-v$,
then $(u+v)/2$ is integral as well, so $4\mid u^2-v^2$.
The preceding argument gives $u^2=v^2$. A nonzero last difference
must therefore have modulus two. As $x_L$ and $y_L$ equal their
own squares, each is zero or one. We conclude $d_L=0$ and remove
that entry.

For $1\le j<L$, multiplicativity gives
$x_{L-j}=\chi(-1)x_j$ and $y_{L-j}=\psi(-1)y_j$. Both signs are
in $\{1,-1\}$. The finite tail bounds and reversal are proved in
[RationalRowHalf](../../TDCSG/Continuation/RationalRowHalf.lean).
[RationalRowCharacter](../../TDCSG/Continuation/RationalRowCharacter.lean)
applies them in `half_rigid`.

* **Equal signs.** The magnitudes $|d_j|$ are symmetric under
  reflection, so the first nonzero difference would also have
  modulus two. After scaling its weight to one, the remaining
  terms have total modulus at most $2\sum_{r=1}^{L-1-j}2^{-r}<2$.
  This is impossible. The strict inequality needs the finite block.
* **Opposite signs.** Now $d_{L-j}=\chi(-1)s_j$. Reversing the
  vanishing block of length $L-1$ gives
  $\sum_{j=1}^{L-1} 2^{j-1}s_j=0$. Since $s_1=2$, divide by two
  and retain the first four positions. The forward equation with
  $d_1=0$ gives the second inequality below.
  $$
    8\mid 1+s_2+2s_3+4s_4,\qquad
    \left|d_2+\frac{d_3}{2}+\frac{d_4}{4}\right|
    \le 2\sum_{j=5}^{L-1}2^{2-j}<\frac12 .
  $$
  Multiplicativity gives $x_4=x_2^2$ and $y_4=y_2^2$.
  The [sharp four-entry estimate](holonomy-digit-norm.md#a-sharp-local-estimate)
  gives a lower bound $3/4$ from the displayed divisibility using
  only $x_2,y_2,x_3,y_3$. This excludes opposite signs.

The digit tables repeating $(1,-1)$ and $(0,1)$ both give $1/3$
at a half. In particular the digit congruence alone cannot replace
the character identities.

## Two real counterexamples

[RationalRowCollision](../../TDCSG/Continuation/RationalRowCollision.lean)
proves both examples by exact polynomial arithmetic and the
intermediate value theorem. At each collision the theorem above
excludes every rational argument in the indicated interval.

1. **Different moduli.** Take the even character modulo eight with
   signs $+,-,-,+$ on the odd residues in increasing order and the
   odd character modulo three with signs $+,-$ on residues one
   and two. They already differ at two. Their respective series are
   $$
      \frac{t(1-t^2)}{1+t^4},\qquad \frac{t}{1+t+t^2}.
   $$
   After clearing denominators, the difference has numerator
   $t^2(1-t^2-2t^3)$. In `cubic_collision` the cubic changes
   sign between $1/2$ and $1$. It decreases strictly there.
2. **Fixed modulus.** On the units $1,5,7,11,13,17,19,23$ modulo
   $24$ take the signs `++----++` and `+-+-+-+-` respectively.
   Both tables vanish on nonunits. Lean checks multiplicativity
   on every pair of residues. Their difference at five is two and
   $$
    (1-t^{24})(G_x(t)-G_y(t))
      =2t^5(1-t^2-t^8+t^{18}).
   $$
   In `level_collision` the last factor is positive at $1/2$
   and negative at $9/10$.

## Exact recovery and resolution

The following consequences are written arguments. For a supplied
period and finite digit alphabet, evaluating a candidate exactly
uses the finite block formula. At $b\ge3$, multiply the observed
$G_x(a/b)$ by $b^L-a^L$ and reduce modulo $b$ in a common
cyclotomic integer ring. Only $a^L x_L$ survives. The inverse
of $a^L$ modulo $b$ and digit separation determine $x_L$.
Subtract its contribution and divide by $b$ to repeat. At $b=2$
one can compare the finite list of characters for a given modulus.
These procedures assume exact field arithmetic. In a finite
regular representation with one eigenline per character and
eigenvalues $G_\chi(t)$, rational weights separate the lines.
Establishing that representation from measurements is a separate
step.

For a common field of degree $D$ and common period $L$, put
$B=b^L-a^L$ and $C=2aB/(b-a)$. If the rows differ, then
$B(G_x-G_y)$ is a nonzero algebraic integer. Its conjugates have
modulus at most $2\sum_{j=1}^L a^j b^{L-j}=C$. Taking its field
norm gives
$$
 |G_x-G_y|\ge \frac{1}{B C^{D-1}}.
$$
This bound can be very small. There is no positive gap uniform
in the modulus at any fixed $0<t<1$. The principal characters
modulo one and a prime $p$ differ just on multiples of $p$, so
the gap is $t^p/(1-t^p)$, tending to zero.

**Next tests.** How does the minimum gap at one fixed modulus
depend on the first differing coefficient? Can a short list of
weights improve that dependence? For algebraic irrational arguments
compare the factors of the difference polynomials after removing
zero and roots of unity. A transcendental argument in the open
unit disk always separates distinct periodic algebraic rows, since
a nonzero block with algebraic coefficients cannot vanish there.

## Related work and replay

[Chidambaram, Mináč, Nguyen and Tân](https://people.math.wisc.edu/~chidambaram3/papers/FeketePolynomials.pdf)
study the period polynomials of principal characters and their
factors. [Bostan and Chapoton](https://doi.org/10.1080/10586458.2024.2379793)
relate periodic coefficients in Dirichlet series to orthogonal
polynomials. [Lam and Leung](https://arxiv.org/abs/math/9511209)
classify possible lengths of vanishing sums of roots of unity.
These provide related questions. The proofs above need no
classification of character polynomials or vanishing sums.

Run the [examples](../../scripts/continuation/RationalRow.lean) from the repository root.

```sh
lake build TDCSG.Continuation.RationalRowCollision TDCSG.Continuation.DigitNormMixed
lake env lean scripts/continuation/RationalRow.lean
```

The script checks the principal rows, both digit tables, the real
failure of injectivity at level 24 and the axioms used by the main
results. The reported axioms are `propext`, `Classical.choice` and
`Quot.sound`.
