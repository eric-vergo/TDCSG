# Sharp stability powers for sparse integer taps

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Fix a set $S$ of $m$ distinct integers, with $m\ge1$. Put taps at $a+jd$ for
$j\in S$, where $a,d\in\mathbb C$ and $d\ne0$. Give them arbitrary
complex weights $w_j$. If $f$ is summable on the plane with counting
measure and
$$
\sum_z |f(z)|\le M,\qquad
\left|\sum_{j\in S}w_j f(z-a-jd)\right|\le\varepsilon
\quad\text{for all }z,
$$
then for every $b\in S$ and every $x$,
$$
|w_b|\,|f(x)|^m\le K_S\,\varepsilon M^{m-1}.
$$
One constant works for all weights, including zeros, and all $a,d,b$.
Even with $a,d,b$ prescribed, no smaller natural power $p$ works with
$M^{p-1}$ on the right, taking the exponent of $M$ to be zero at $p=0$.
A single choice of nonzero weights defeats
all smaller powers on finite inputs of mass at most one.
[Upper bound](../../TDCSG/Walls/SparsePower.lean) ·
[Least powers](../../TDCSG/Walls/SparsePowerLowerSharp.lean) ·
[Signed indices](../../scripts/walls/SparsePower.lean)

**Fixed weights.** Shift the indices to be nonnegative, absorbing the
shift in $a$, and put $P(X)=\sum_jw_jX^j$. For $P\ne0$, let $r$ be
the largest multiplicity of a root on the unit circle, or zero if
there are none. The least natural power in
$|f(x)|^p\le K_P\varepsilon M^{p-1}$ is **$r+1$**. The constant is
uniform in the nonzero translation step. Theorems `fixed_iff` and
`fixed_isLeast` give the criterion and the minimum. For example,
$(X-2)^{17}$ allows linear recovery while $(X-1)(X+1)$ requires
power two. The zero polynomial admits no power.

## Removing factors without losing the exponent

Write $T f(x)=f(x-d)$. The residual, up to translation, is
$P(T)f$. Fix a target power $p>0$. Write $P$ as a scalar times
a product of $D$ factors $uX+v$ with $\max(|u|,|v|)=1$, where
$D$ bounds its degree. Constant factors fill unused slots.
[Translation action](../../TDCSG/Walls/SparsePowerBasic.lean) ·
[Factorization](../../TDCSG/Walls/SparsePowerFactors.lean)

At any tuple whose product has no root on the unit circle of multiplicity at least
$p$, the power-$p$ estimate holds throughout a neighborhood of the
tuple, with one constant for the normalized products. Induct on the
number of factors. Fewer than $p$ factors give a polynomial of degree
below $p$. One coefficient stays bounded away from zero locally, so
the [progression estimate](../review/inversion.md) with $p$
slots applies.

With at least $p$ factors, one of two tests succeeds.

* If $|u|\ne|v|$, reverse triangle at a point of maximum modulus,
  or one step beyond it, gives
  $\|(uT+v)f\|_\infty\ge\big||u|-|v|\big|\,\|f\|_\infty$.
* If two factors $L_i=u_iX+v_i$ have nonzero determinant
  $\Delta=u_1v_2-u_2v_1$, then
  $u_1L_2(T)f-u_2L_1(T)f=\Delta f$. At least one output has peak
  at least $|\Delta|\,\|f\|_\infty/2$.

If both tests fail, all factors have the same root on the unit circle, a
contradiction. A successful test remains quantitative nearby. Take
the output of the selected factor as the new input. Its mass is at
most $2M$ and applying the remaining factors gives the same residual.
At the original tuple, either possible remaining product inherits the
multiplicity bound. Intersect their induction neighborhoods. This
permits the selection to depend on the input.
[Peak and mass estimates](../../TDCSG/Walls/SparsePowerStep.lean) ·
[Local induction](../../TDCSG/Walls/SparsePowerLocal.lean)

For $p=m$, every normalized product supported in $S$ passes the
multiplicity test. Indeed $X P'-kP$ deletes term $k$, keeps
every other occupied exponent and loses at most one order of vanishing.
Induct down to a monomial. This classical fact is
[Mattarei, Lemma 1](https://arxiv.org/pdf/math/0512239#page=1),
proved here in [`no_power`](../../TDCSG/Walls/SparsePowerOrder.lean).
The missing coefficients vanish on a closed subset of the compact
space of factor tuples. A finite subcover gives a common estimate
there. All coefficients of the normalized products are bounded on
this space. Restoring the scalar cancels it against the selected
weight on the left. No continuous ordering of roots is needed.

## Sharpness

The [lower bound](sparse-power-lower.md) uses Lagrange weights on
the prescribed nodes to force a factor $(1-X)^{m-1}$. For example,
the [four taps](../../scripts/walls/SparsePowerLower.lean) at $0,2,3,7$ with
weights $-10,42,-35,3$ defeat power three. For a fixed polynomial
with a root $u$ of order $r$ on the unit circle, apply the order-$r$
[box construction](../../TDCSG/Walls/MaskPowerLower.lean) to $P(uX)$.
A [phase change](../../TDCSG/Walls/SparsePowerLower.lean) transfers the
example to $P(T)$ without changing the mass or peak.

The proof gives no explicit $K_S$ and no bound independent of the
integer pattern. In particular it leaves open whether power four
works with one constant for all placements of four distinct taps.
