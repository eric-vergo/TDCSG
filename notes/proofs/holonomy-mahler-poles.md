# Detecting Mahler cancellation from a block of poles

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $b\ge2$ be an integer, $p\in\mathbb Q[X]$ with $p(0)=0$, and
$S_p(x)=\sum_{j\ge0}p(x^{b^j})$. Write
$$
D_p(s)=\sum_{n>0}p_n e^{-s\log n},\qquad
F_p(s)=\frac{D_p(s)}{1-e^{-s\log b}},\qquad s_k=\frac{2\pi i k}{\log b}.
$$
**For real algebraic $0<x<1$, $S_p(x)$ is algebraic exactly when
$F_p$ extends analytically across a chosen block of $|\operatorname{supp}p|$
consecutive points $s_k$.** The first index can be any integer.
For a transcendental reading each such block contains a simple pole.
For $p=0$ the block is empty. See `isAlgebraic_weighted_iff_removable`
and `pole_of_transcendental` in the
[recovery proof](../../TDCSG/Continuation/MahlerPolesRecovery.lean).

## What the samples recover

In $\Re s>0$, `hasSum_quotient` sums $D_{p(X^{b^j})}(s)$ over $j$.
The denominator vanishes exactly at the $s_k$, with derivative $\log b$.
The [local proof](../../TDCSG/Continuation/MahlerPolesBasic.lean) gives
$\lim_{s\to s_k}(s-s_k)F_p(s)=D_p(s_k)/\log b$. A zero residue means
agreement on a punctured neighbourhood with an analytic function.
A nonzero residue gives meromorphic order $-1$ and divergence in norm.
Lean assigns zero to the quotient at every $s_k$. For $X-X^b$ its
punctured germ is one. For $X$ every candidate is a pole.

For $b\nmid m$ let $c_m=\sum_{j\ge0}p_{mb^j}$. Take a known finite set
$H$ of such positive heads containing every head with $c_m\ne0$.
The [node calculation](../../TDCSG/Continuation/MahlerPolesNodes.lean)
gives
$$
D_p(s_{k+j})=\sum_{m\in H}c_m m^{-s_k}u_m^j,\qquad
u_m=e^{-2\pi i\log_b m}.
$$
Two positive indices have the same node exactly when one is the other
times a nonnegative power of $b$. Thus the heads give distinct nodes
even for composite $b$. For each $m\in H$ let $L_m$ be the Lagrange
polynomial taking value one at $u_m$ and zero at the other nodes.
With $h=|H|$, `decode_residue` gives
$$
c_m=m^{s_k}\sum_{j=0}^{h-1}[X^j]L_m\,(\log b)\operatorname{Res}_{s_{k+j}}F_p .
$$
By `decode_error`, errors at most $\varepsilon$ in the **scaled**
residues perturb this estimate by at most
$\varepsilon\sum_{j<h}|[X^j]L_m|$, independent of $k$.

No evaluation point enters `chainTest_iff_block`. Removability on
any block at least as long as the number of nonzero totals is equivalent
to cancellation of every chain. Equivalently, the right half-plane
quotient extends to an entire function (`chainTest_iff_entire`).
The [chain test](holonomy-mahler-chain.md) supplies the normalized
$q$ with $p=q-q(X^b)$, giving the extension $D_q$. The hypothesis on
$x$ enters through the [value theorem](holonomy-mahler-value.md).
At the transcendental input of
[`transcendental_input`](../../scripts/reviews/ScaleChainReview.lean) with $b=2$,
$S_X(x)=1/2$ despite the poles at every index. The summand $X-X^2$
has every index removable and gives the transcendental value $x$.

For a finite family at a common base, take a common degree bound $D$.
Sample each residue column on the same block of length $D$.
`finrank_weighted_eq_residue`
identifies the rational rank of these complex columns with the rational
dimension of the readings modulo algebraic reals.
[Rank proof](../../TDCSG/Continuation/MahlerPolesRank.lean)

## Sharpness and precision

The [Lean controls](../../scripts/continuation/MahlerPoles.lean) give three limits.

- `sharp_blocks` uses $b=2^N$ and $p=\sum_{j<N}X^{2^j}$ for every
  $N>0$. The support has size $N$. Indices $1,\ldots,N-1$ are
  removable, and index zero is a pole. This proves sharpness when
  the base may vary.
- `even_stride` uses $b=4$ and $X-X^2$. Every even index is removable,
  yet index one is a pole.
- `weak_residues` fixes $b=2$ and $p=X^{2n+1}-X^{2n+3}$.
  For any finite menu of indices and any positive tolerance, some
  $n$ makes all those residues smaller than the tolerance in modulus.
  Index one remains a pole and $S_p(1/2)$ is transcendental.
  The two frequencies approach one another as the exponents grow.
  For broader conditioning estimates see
  [Batenkov, Demanet, Goldman and Yomdin](https://arxiv.org/abs/1809.00658).

The [sevenfold experiment](../../scripts/continuation/WindowScaleSum.lean) uses
strict motions at levels $5\cdot7^j$ chosen externally. `seven_readings`
works at every radius strictly above $1.623576155884372$. The normalized
distances sum to $S_{X^5}(\lVert c\rVert)$ for the algebraic contraction
$c$. The base-seven quotient has a simple pole at every candidate.

## Mellin integral

For $\Re s>0$, [`hasMellin_weighted`](../../TDCSG/Continuation/MahlerPoles.lean)
proves absolute integrability and
$$
\int_0^\infty t^{s-1}S_p(e^{-t})\,dt=\Gamma(s)F_p(s).
$$
Scaling the argument by $b^j$ scales the integral of the absolute
value by $b^{-j\Re s}$, justifying the interchange. Compare
[Flajolet, Gourdon and Dumas, Eq. 6 and Lemma 2](https://specfun.inria.fr/dumas/Publications/FlGoDu95.pdf#page=4).
The extra gamma factor matters at zero. `tendsto_mellin_zero` gives
$\lim_{s\to0}s^2\Gamma(s)F_p(s)=D_p(0)/\log b$.

A further test is to bound the required precision from the base,
degree and coefficient denominators alone. The error estimate above
takes the head set as data.
