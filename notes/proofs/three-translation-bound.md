# A sharp power for three weighted translations

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $a,b,d$ be distinct complex numbers. Suppose $c$ is absolutely
summable for counting measure on the plane, $\sum_x|c(x)|\le M$, and
$$
 |u c(z-a)+v c(z-b)+w c(z-d)|\le\varepsilon
 \qquad\text{for every }z.
$$
The weights may be complex. The positions can be noncollinear.

**Theorem.** If $|u|\ge |v|+|w|$, then for every $x$ and each
$t\in\{u,v,w\}$,
$$
 |t|\,|c(x)|^3\le 4802\,\varepsilon M^2.
$$
The exponent three is the least natural exponent that works uniformly
in this class. The constant need not be optimal.
[`dominant_bound` and `dominant`](../../TDCSG/Walls/MaskThree.lean)

With a positive gap $g=|u|-|v|-|w|$, taking the supremum directly gives
$g\|c\|_\infty\le\varepsilon$. The cubic bound is useful when the gap
vanishes or has no positive lower bound. It improves the
[general exponent four](walls-mask-power.md) in this regime without
requiring an [arithmetic progression](../review/inversion.md).

## Why returning paths cost a square root

Assume $u\ne0$. Put $f=|c|$, $p=|v/u|$, $q=|w/u|$ and
$\delta=\varepsilon/|u|$. The triangle inequality gives
$$
 f(x)\le\delta+p f(x+A)+q f(x+B),
 \qquad A=a-b,\quad B=a-d.
$$
Both steps are nonzero. They may coincide in this inequality.
Let $P$ be the sum of the two weighted translations. Since $p+q\le1$,
iteration gives $f(x)\le n\delta+P^n f(x)$.

Sum over $0\le n<N$. A path with $j$ first steps and $k$ second
steps contributes to $x+jA+kB$ with aggregate weight
$$
 \binom{j+k}{j}p^j q^k \le \frac{6}{\sqrt{1+\min(j,k)}} .
$$
The [binomial estimate](../../TDCSG/Walls/MaskThreeBinomial.lean)
uses Mathlib's Stirling inequalities and the weighted arithmetic and
geometric mean inequality. It includes zero probabilities. Compare
[Robbins on explicit factorial bounds](https://doi.org/10.2307/2308012).

At a fixed endpoint, specifying either count fixes the other because
both steps are nonzero. Split according to which count is smaller.
In each part every value of the smaller count occurs at most once.
The total weight at this endpoint is at most $24\sqrt N$. This
remains true for opposite steps that can return repeatedly to the
starting point. Summing against $f$ yields
$$
 N f(x)\le N^2\delta+24\sqrt N\,M .
$$
If $f(x)>0$, take $m=\lceil48 M/f(x)\rceil$ and $N=m^2$.
Then $48M\le m f(x)\le49M$, so $f(x)\le2m^2\delta$.
The constant is $2\cdot49^2$.
[`walk_bound`](../../TDCSG/Walls/MaskThreeWalk.lean)

## The obstruction off a progression

At positions $0,1,3$ choose weights $2,-3,1$. The middle weight
dominates at equality. The residual equals $2D(z)+D(z-1)$ where
$D(z)=c(z)-2c(z-1)+c(z-2)$. The finite second-difference witnesses
therefore rule out every uniform natural exponent less than three.

Replace the middle coefficient by $-3+\eta$ with $0<\eta<1$.
Every magnitude is now less than the sum of the other two. On
unit-mass examples the perturbation costs at most $\eta$ in residual.
Taking $\eta$ at most the second-difference error rules out smaller
uniform exponents in this class too. The perturbation depends on the
example. A cubic upper bound for general strict triangles at arbitrary
positions remains open.
[`skipped_lower` and `strict_triangle_skipped_lower`](../../TDCSG/Walls/MaskThreeSharp.lean)

The [independent tests](referee-report-cost-chord.md) put the quadratic
failure and cubic estimate on the same finite signal. A constant
signal illustrates why absolute summability is essential.

## Reproduction

```sh
lake build TDCSG
lake env lean scripts/walls/MaskThree.lean
```

The [controls](../../scripts/walls/MaskThree.lean) include complex weights on
a triangle and exact cancellation when the dominant position is repeated.
