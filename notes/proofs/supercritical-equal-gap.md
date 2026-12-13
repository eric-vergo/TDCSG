# Three different thresholds for equal large orders

Eric Vergo and OpenAI GPT-6.3 Astra

Take both orders equal to $n$. Let $F$ be the first radius of an infinite
orbit, $U$ the infimum for every overlap orbit to be infinite, and $T$ the
corresponding infimum on the full closed union. Both universal conditions
include nonemptiness of their seed domains.

For $n\ge110$ the [explicit gap](../../TDCSG/Supercritical/EqualGap.lean#L102) is

$$
F+\frac{3}{n^2}<U.
$$

For $n\ge111$ the [three thresholds](../../TDCSG/Supercritical/EqualGap.lean#L125)
satisfy $1<F<U<2=T$. In particular some infinite orbit exists while a finite
orbit still lies in the overlap. Once every overlap orbit is infinite, the
centers can still be fixed until radius two.

## The first infinite orbit

Put $x=\pi/n$, $s=\sin x$, $q=e^{-2ix}$ and $t=s^2$.
The library's [lens branching bound](../../TDCSG/CriticalRadius/LensBranch.lean#L542)
and [four-block construction](../../TDCSG/CriticalRadius/UniformUpperBound.lean#L432)
give the two sides of the following inequality for $n\ge25$.

$$
\sqrt{1+8t}=|2-q|\le F\le |2-q|+272|1-q|^4
=\sqrt{1+8t}+4352t^2.
$$

The [translation into the half-angle](../../TDCSG/Supercritical/EqualGap.lean#L33)
uses $|1-q|^2=4t$ and the equality of the first and critical radii.
To see why the upper construction uses short blocks, write $A$ and $B$ for
the full-plane turns about the left and right centers. Composing them in
the two orders gives $q^2z\pm(1-q)^2$. Composing those two maps in opposite
orders gives the words $ABBA$ and $BAAB$, with common linear part $q^4$ and
opposite displacements $\pm(q^2-1)(1-q)^2$. The latter have norm at most
$2|1-q|^3$. The four-block construction verifies the disk tests and obtains
two collinear translations of irrational ratio. Its fourth-order margin above
the branching bound is crucial for the numerical comparison.

## Why the polygon orbit still obstructs universal infinitude

Write $N=\sqrt{\sec^2 x+16t}$ for the polygon contact radius.
For $n\ge7$ the [secant obstruction](../../TDCSG/Supercritical/QuadraticLower.lean#L113)
gives $\sec x<F\le U$. Every overlap orbit is infinite at $U$ by
[attainment](../../TDCSG/Supercritical/Domains.lean#L278). If $U<N$, the
[two polygons](../../TDCSG/Supercritical/Necklace.lean#L386) would give a finite
overlap orbit at that radius. Hence
[$N\le U$](../../TDCSG/Supercritical/EqualGap.lean#L60). This argument uses
the strict upper endpoint in the polygon calculation and works without any
monotonicity assumption on the growing overlap.

For $n\ge110$ one has $4/n^2\le t\le1/1210$ by
$2x/\pi\le\sin x\le x$ and $\pi<3.15$. Thus

$$
F\le1+4t+4352t^2\le1+\frac{38}{5}t,
\qquad
N\ge\sqrt{1+17t}\ge1+\frac{42}{5}t.
$$

The second estimate uses $\sec^2 x\ge1+t$ and squaring of the proposed
lower bound. The difference is at least $4t/5\ge16/(5n^2)>3/n^2$.
For $n\ge111$ the [large-order upper bound](../../TDCSG/Supercritical/LargeOverlap.lean)
gives $U\le 1+110/n<2$ and $T=2$.

## Examples and scope

| Order | Consequence |
|---|---|
| $110$ | $U-F>3/12100$. The linear upper bound on $U$ is exactly $2$. |
| $111$ | $U-F>3/12321$ and $U\le221/111<2=T$. |
| $1400$ | $U-F>3/1960000$ and the [quadratic upper bound](../../TDCSG/Supercritical/QuadraticOverlap.lean#L57) gives $U\le1+1/98$. |

The estimates for $F$ use equal orders. The
[exact overlap theorem](supercritical-sharp-overlap.md) gives $U=N$
for $n\ge629$. Determining the exact overlap radius at smaller
orders requires separate arguments.
