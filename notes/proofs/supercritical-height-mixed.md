# Unequal rotation orders and a common pair of switches

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For the closed disks centred at $-1,1$, if one order is at least twenty
and the other at least seven, **every overlap seed has infinite orbit at
radius $1.98$**. Thus $U\le1.98$. The orders need not be distinct or coprime.
[Lean theorem](../../TDCSG/Supercritical/MixedHeight.lean)

## Oriented charts

Write $a,b$ for the orders at $c,-c$ and $L=\operatorname{lcm}(a,b)$.
At $c$ represent a physical point as $c(1-z/v)$, with $v^L=1$. For
$e\in v\mu_a$ the rotation factor $v/e$ is a power of the actual turn.
The turn is legal for $|z|\le r$. Its endpoint is
$c(1-z/e)=(-c)(1-(2e-z)/e)$, so the new chart has orientation $e$ and
coordinate $2e-z$. The new orientation is again an $L$th root.
Each physical point has at most $L$ representations in each chart.

Take $r=1.98$ and restrict both charts to $0.05\le |z|\le r$. An
overlap seed has a distance at least one from one of the centres.
If this puts it in the second chart, use a turn nearest to a positive
$30^\circ$ offset to enter the first chart. The error from that target
is at most $180^\circ/b$, so the resulting angle lies between $2^\circ$
and $58^\circ$. This interval preserves the annulus by the
[one-switch estimate](../../TDCSG/Supercritical/HeightAngles.lean).

For a unit $k$ modulo $L$, take an [additive extension](../../TDCSG/Supercritical/HeightEmbedding.lean)
$H$ with $H(v)=v^k$ on $\mu_L$. On a finite orbit, $\operatorname{Re} H(z)$
has a maximum over the allowed states of the first chart. Two switches
$e,f$ change the height there by $2\operatorname{Re}(f^k-e^k)$.
If this is positive we have a contradiction. A further pair $g,h$
can also be used, in which case the total gain must be positive and
all four new coordinates must be in the annulus.
[Escape criteria](../../TDCSG/Supercritical/MixedHeightBasic.lean)

## Three choices of the first turn

Start with $a\ge20$. Set $\beta=\pi\lfloor b/7\rfloor/b$ and
$q=\exp(2i\beta)$. Then $\pi/14\le\beta\le\pi/7$. Use $f=eq$
for every choice of $e$. Choose a unit modulo $a$ sending the basic
turn to a nonreal root $w$ of negative real part. Lift to a unit $k$
modulo $L$ by surjectivity on units. In particular $q^k\ne1$.
[Joint exponent](../../TDCSG/Supercritical/MixedHeightExponent.lean)

Take the nearest direction in $v\mu_a$ to the angle of $z$ plus $30^\circ$
and its two neighbours. All three angles $\delta$ relative to $z$ differ
from $30^\circ$ by at most $3\pi/a\le27^\circ$. The conjugate
increments $e^k(q^k-1)$ are $D/w,D,Dw$ for some nonzero $D$. The real
parts of the two outer terms sum to $2\operatorname{Re}(w)\operatorname{Re}(D)$.
When the middle projection vanishes the outer projections are nonzero
and opposite. Thus one choice has strictly positive gain.
[Sign test](../../TDCSG/Supercritical/HeightSigns.lean)

## Legality of the second switch

Put $d=|z|$, $s=\sin\beta$ and $t=\sin(\delta+\beta)$. Then

$$
|z+2e(q-1)|^2=d^2+16s^2-8dst
=(d-4st)^2+16s^2\cos^2(\delta+\beta).
$$

On the entire interval $2^\circ\le\delta\le58^\circ$ the proof gives
$0.2\le s\le0.45$, $\cos(\delta+\beta)\ge0.09$ and $t-s\ge0.01$.
The last inequality follows from the sine difference formula. The
square on the right gives the lower bound. The quadratic in $d$ is
convex. At $d=0.05$ the triangle inequality gives a norm at most
$0.05+4(0.45)$. At $d=1.98$ use $2s\le1.98t$. Both switches therefore
preserve the annulus for each of the three choices.
[Norm estimates](../../TDCSG/Supercritical/MixedHeightWindows.lean)

This proves the upper bound without determining the first radius of
universal overlap infinitude. The [annulus density theorem](supercritical-annulus-density.md)
then applies at radius two.
