# How far can the seed and both radii move?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

[Hearn et al.](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf#page=7)
use frontier search to count destinations and explain why even very large
counts leave the critical radius uncertain. Here a single explicit tolerance
protects all disk decisions up to a prescribed depth. It also gives a lower
bound on orbit size near an infinite seed.

Import [TDCSG.CriticalRadius.WordMargin](../../TDCSG/CriticalRadius/WordMargin.lean).
The library theorems are in `TDCSG.CriticalRadius.WordMargin`.

## The tolerance

Let $N=\operatorname{lcm}(m,n)\ge3$, $K=\mathbb Q(\zeta_N)$ and
$e=\varphi(N)/2-1$. The seed $x$ is an algebraic integer in $K$ whose
conjugates have modulus at most $H$. For a nonnegative radius $r$ with
$r^2=P/Q$ and $Q\nmid P$, take positive integers $P,Q$. More generally,
`Radius` requires that $r^2$ is not an algebraic integer and $Qr^2$ is
an algebraic integer in $K$ with conjugates bounded by $P$, where $Q\ge2$.
Define

$$
 g_r(L)=\frac{1}{Q(2r+1)\big(P+Q(H+2L+1)^2\big)^e}.
$$

Give the other radius $s$ its own data. For every signed physical word
of length at most $L$, including skipped letters, [`stable`](../../TDCSG/CriticalRadius/WordMarginStability.lean)
applies when
$$
 |x-y|+\max\{|r'-r|,|s'-s|\}<\min\{g_r(L),g_s(L)\}.
$$
Every prefix image stays exactly $|x-y|$ from its counterpart. Both next
disk tests agree strictly. With $y=x$ the images agree. With $y$ moving,
different images remain different (`word_ne`). Equal images can split
immediately, as the identity and a left turn do at $x=-1$. At a rim tie
even the first decision can change. The [checks](../../scripts/critical-radius/WordMargin.lean)
include these controls and an inverse skipped at orders $(5,7)$ with
both radii and the seed moving.

For the [arithmetic estimate](../../TDCSG/CriticalRadius/WordMarginBasic.lean),
subtract the tested centre from a prefix image to obtain $z$ of conjugate
bound $H+2L+1$. The nonzero algebraic integer $Q(z\bar z-r^2)$ has field norm
of absolute value at least one. Retain the physical conjugate pair.
If $\bigl||z|-r\bigr|\le1$, use $|z|+r\le2r+1$. Larger errors already exceed the
gap. Matched moves are isometries. Applying the norm argument to the
difference of two images separates distinct ones by at least $2g_r(L)$.

## Costs and counts

For equal orders `wordCost_slack` puts every accepted spelling, including
the empty one, at cost at most $r-g_r(L)$. This cost requires every
letter to be active. For physical words `lt_encard_orbit` transfers
more than $L$ distinct points to the perturbed orbit. Until the orbit
is exhausted each extra step supplies a new point. Choose one short
word per point and apply `word_ne`. If the seed stays fixed and the
original orbit has at most $L$ points, `orbit_eq` gives equality of orbits.

For [admissible orders](critical-projection-height.md), let $R_k$ be
the least common radius at which some seed reaches $k+2$ distinct
affine frames. At a common radius $r$ with infinite orbit,
`threshold_gap` gives $R_k+g_r(k+1)\le r$. Indeed more than $k+1$
endpoints require at least $k+2$ affine frames.
If this seed is infinite at the first radius and the arithmetic hypotheses
hold there, the exponent is $2e$ in place of the general
[$4e$](critical-mixed-frame-gap.md).

At $B=1.623576155884372$, [zero has an infinite orbit](../../TDCSG/CriticalRadius/RotationCentresSeven.lean).
Use $a_L=1/(2\cdot10^{88}(L+1)^4)$. Then `seven_slack` gives clearance
$a_L$ and `seven_orbit` guarantees more than $L$ points whenever
$|y|+\max\{|r'-B|,|s'-B|\}<a_L$. The script carries each accepted
affine frame to a strict motion at $B-a_L/2$ (`seven_motion`), quantifying
the [strict-return argument](../../scripts/continuation/StrictReturnEndpoint.lean).
There is no depth-independent conclusion here and equality of $B$ with
the first radius remains open.

## A test allowing ties

In [WordMarginChecks](../../scripts/critical-radius/WordMargin.lean), suppose orbit sizes
of $x$ are unbounded at common radii strictly below $r$. If the orbit at
$t\ge0$ has at most $L$ points, a larger orbit below $r$ must use a new
disk test. At its first exit the old point has a spelling of length at
most $L$. Thus `omitted_test` gives $t<|z|<r$ with conjugates bounded by
$H+2L+1$. For any number field $E$ containing $K$ and $r^2$,
`orbit_separation` and the [quotient bound](critical-depth-height.md)
give one $C>0$ for all such $L,t$ with
$$
 1\le C(r^2-t^2)(H+2L+1)^{[E:\mathbb Q]-2}.
$$
If for every natural exponent and every $C>0$ some such $L$ and
$0\le t<r$ violate the inequality, $r$ is transcendental
(`transcendental_of_slow_growth`). At $B$ the growth hypothesis holds
and the small-error hypothesis fails. The next test is to bound how
close consecutive exit distances at a fixed seed come to its own
threshold. Applying this to the first radius requires identifying a
seed with unbounded sizes strictly below that radius.

Replay with `lake build TDCSG` and `lake env lean scripts/critical-radius/WordMargin.lean`.
