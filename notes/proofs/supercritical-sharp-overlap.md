# The exact overlap threshold at large equal orders

Eric Vergo and OpenAI GPT-6.3 Astra

At every equal order $n\ge629$, every point of the closed overlap has an
infinite orbit exactly when

$$
r\ge U_n=N_n=\sqrt{\sec^2(\pi/n)+16\sin^2(\pi/n)}.
$$

This is the first additional contact of the two regular polygons through
the lens corners. [SharpOverlap.lean](../../TDCSG/Supercritical/SharpOverlap.lean)
identifies the infimum in `overlapSuperRadius_eq_necklaceRadius` and gives
the full interval in `allInfinite_overlap_iff_necklaceRadius_le`. The cutoff
629 suffices for this proof. It need not be optimal.

## Excluding finite orbits at contact

The [two-polygon orbit](../../TDCSG/Supercritical/Necklace.lean) gives the
[lower bound](../../TDCSG/Supercritical/EqualGap.lean). To prove the reverse
inequality, set $r=N_n$, $b=2\sin(\pi/n)$ and $s=b^2$.
The estimate $\pi<3.1416$ gives $b<2\pi/n\le1/100$.

Suppose a finite orbit meets the overlap. Take its union with the orbits
of the negated, conjugated and negated conjugate seed. Negation exchanges
the centres and conjugation reverses the turns. For equal orders the
resulting union is still finite and is closed under both symmetries.
Minimize the norm on its intersection with the closed overlap.
Apply the symmetries to obtain a minimizer $x$ with both coordinates
nonnegative. Its own orbit is contained in the finite union and no point
of this orbit in the overlap has smaller norm. The
[geometric descent at contact](supercritical-sharp-overlap-geometry.md)
now gives $|x|\le3s/4$.

Write $u=e^{-2\pi i/n}$. The [four-block construction](../../TDCSG/CriticalRadius/UniformUpperBound.lean)
gives an infinite orbit **from zero** at

$$
r_0=|2-u|+272|1-u|^4=\sqrt{1+2s}+272s^2.
$$

For $0\le s\le1/10000$ we have
$\sqrt{1+2s}\le1+s$ and $1+9s/5\le\sqrt{1+4s}\le N_n$.
Consequently

$$
r_0+|x|\le1+s+272s^2+3s/4\le1+9s/5\le N_n.
$$

[Moving the seed by its distance from zero](../../TDCSG/CriticalRadius/SeedThreshold.lean)
preserves infinitude when the radius is increased by that distance.
Thus $x$ has infinite orbit at contact, contradicting finiteness.
[Persistence on the growing overlap](../../TDCSG/Supercritical/OverlapMono.lean)
includes all larger radii.

## Algebraicity and limits

Since $u$ is a root of unity, $|2-u|$ is algebraic. The identity
$|2-u|^2=1+8\sin^2(\pi/n)$ gives algebraicity of the squared sine and hence
the squared cosine. The contact radius is therefore algebraic.
For $n\ge629$ the same conclusion holds for the overlap threshold.

Let $F_n$ be the first radius admitting an infinite orbit in the union.
Substitution in the [equal-order limits](supercritical-equal-gap-limits.md)
gives the following [three limits in Lean](../../TDCSG/Supercritical/SharpOverlapLimits.lean).

$$
n^2(U_n-1)\longrightarrow\frac{17\pi^2}{2},\qquad
n^2(U_n-F_n)\longrightarrow\frac{9\pi^2}{2},\qquad
\frac{U_n-1}{F_n-1}\longrightarrow\frac{17}{8}.
$$

The union threshold remains two in this range of orders.
