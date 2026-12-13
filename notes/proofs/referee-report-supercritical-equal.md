# Referee report on the exact equal-order overlap threshold

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For equal orders $n\ge629$, the overlap infimum $U_n$ is the
algebraic polygon contact radius $N_n$. Every closed-overlap seed
has infinite orbit exactly for $r\ge N_n$, including at contact.
The first radius $F_n$ has scaled excess tending to $4\pi^2$, and
$n^2(U_n-1)$ tends to $17\pi^2/2$. The ratio of their excesses
tends to $17/8$. The finite-order estimates give
$U_n-F_n>3/n^2$ already at $n\ge110$ and $U_n<2=T_n$ at
$n\ge111$.
[Article](../supercritical-radii.md#exact-overlap-threshold-at-large-equal-orders) ·
[Finite-order guide](supercritical-equal-gap.md) ·
[Exact threshold guide](supercritical-sharp-overlap.md)

## Finite-order comparison

1. Write $x=\pi/n$, $t=\sin^2 x$ and $u=\exp(-2ix)$. The
   unit norm of $u$ and its real part $1-2t$ give
   $|1-u|^2=4t$ and $|2-u|^2=1+8t$. The branching bound
   applies because an infinite orbit exists at some radius for
   every $n\ge25$. The equal-order critical radius agrees with
   $F_n$. The four-block upper bound has error $272|1-u|^4$,
   which is exactly $4352t^2$. This gives the two-sided
   inequality at and above $n=25$.
   [Branching bound](../../TDCSG/CriticalRadius/LensBranch.lean#L542) ·
   [Four-block bound](../../TDCSG/CriticalRadius/UniformUpperBound.lean#L432)
2. For $n\ge7$, the half-step secant is strictly below $F_n$,
   hence below $U_n$. The universal overlap condition holds at
   $U_n$ by attainment. Were $U_n$ strictly below the polygon
   contact radius $N_n$, the polygon orbit would be a finite
   orbit in that overlap. This proves $N_n\le U_n$ and uses the
   polygon obstruction within its strict range.
   [Polygon obstruction](../../TDCSG/Supercritical/Necklace.lean#L386) ·
   [Overlap attainment](../../TDCSG/Supercritical/Domains.lean#L279)
3. At $n\ge110$, the chord estimate
   $2x/\pi\le\sin x\le x$, with $0<x\le\pi/2$ and
   $\pi<3.15$, gives $4/n^2\le t\le1/1210$.
   Squaring the proposed bound gives $\sqrt{1+8t}\le1+4t$.
   The fourth-order error satisfies $4352t^2\le(18/5)t$,
   yielding $F_n\le1+(38/5)t$. The polygon radicand
   $\sec^2 x+16t$ is at least $1+17t$. The inequality
   $(1+(42/5)t)^2\le1+17t$ follows from the same upper
   bound on $t$ and gives $N_n\ge1+(42/5)t$. The resulting
   gap is at least $(4/5)t\ge16/(5n^2)>3/n^2$.
4. At $n=110$ the sufficient bound $1+110/n$ on $U_n$ equals
   two, and the explicit $F_n$–$U_n$ gap still applies. At
   $n\ge111$, $1+110/n<2$ gives the strict overlap–union gap.
   The quadratic upper bound at $n=1400$ simplifies to
   $U_n\le1+1/98$.
   [Equal-order statements](../../TDCSG/Supercritical/EqualGap.lean) ·
   [Quadratic upper bound](../../TDCSG/Supercritical/QuadraticOverlap.lean#L57)

## Excluding finite orbits at contact

1. Put $b=2\sin(\pi/n)$, $s=b^2$ and $u=a-it=\exp(-2\pi i/n)$.
   With $\tau=\tan(\pi/n)$, the identities are
   $a=1-s/2$, $a^2+t^2=1$, $t\tau=s/2$ and
   $N_n^2=1+4s+\tau^2$. The proof assumes $b\le1/100$ so
   $s\le1/10000$. The bound $\pi<3.1416$ gives the small
   chord already at $n=629$, since $2\sin(\pi/n)<2\pi/n$.
2. If a finite orbit meets the overlap, take the union of the
   orbits of its seed and the three reflected seeds. At equal
   orders this union remains finite and is closed under negation
   and conjugation. Both symmetries preserve the overlap and norm.
   A minimum on the intersection therefore gives a first-quadrant
   minimum whose own orbit is finite. The proof only needs
   minimality among that orbit's overlap points.
3. For $p=x+iy$ with $x,y\ge0$, a counterclockwise turn around
   the right center decreases the real part strictly if $y>\tau$,
   using $t\tau=s/2$. Its distance to that center is preserved,
   and the decrease reduces both the norm and the distance to the
   left center. Thus $y\le\tau$. Next take
   $Q(z)=u^2z-su$, the two clockwise turns about the left and
   right centers. If $x>3s/5$, the estimates $a\ge99/100$
   and $y\ge0$ give $ax+ty>s/2$ and hence
   $|Q(p)|^2<|p|^2$. Its real part lies between $-x$ and $x$
   by $a^2+t^2=1$ and $ty\le s/2$. This keeps the pair legal
   and gives $x\le3s/5$ by minimality.
4. With $P(z)=\overline{Q(\bar z)}$, the compositions $PQ$
   and $QP$ translate by $-2s\bar u$ and $-2su$, respectively.
   If $y>2st$, the point $z=p-4ist$ has smaller norm and the
   same real part, so it stays in the overlap. The two paths
   from $p$ and $z$ through $Q(p)$ and $P(z)$ share an endpoint
   $w=p-2s\bar u$. The intermediate endpoints are in the
   overlap by the two coordinate bounds. In each pair the first
   turn starts in its disk, and the second preserves distance to
   its center, so the pair's endpoint certifies that second turn.
5. At $w$ the right center is farther away. Its squared distance
   is bounded by $(1+2sa)^2+(\tau-2st)^2$, which equals $N_n^2$
   by the unit and half-angle identities. The bound reaches
   equality at $p=i\tau$. Closed-disk membership is what lets
   both paths use this common endpoint. Reversing the path from
   $z$ reaches $z$ in the orbit of $p$, contradicting minimality.
   Thus $y\le2st$, and $|p|\le x+y\le3s/4$ follows from
   $t\le1/100$.
   [Geometric descent](../../TDCSG/Supercritical/SharpOverlapGeometry.lean) ·
   [Disk tests](supercritical-sharp-overlap-geometry.md)
6. The refactored four-block theorem exposes infinitude of the
   orbit of zero at
   $r_0=|2-u|+272|1-u|^4=\sqrt{1+2s}+272s^2$. The previous
   critical-radius inequality follows from this same statement
   with the same hypotheses. The proof has
   $r_0+3s/4\le1+9s/5\le N_n$ because $s\le1/10000$.
   The seed transport theorem includes perturbations equal to the
   radius margin. It gives an infinite orbit for the chosen
   minimum at a radius at most $N_n$. Monotonicity for a fixed
   seed contradicts the assumed finite orbit at contact.
   Persistence on the growing overlap then gives all $r\ge N_n$.
   [Zero-seed bound](../../TDCSG/CriticalRadius/UniformUpperBound.lean) ·
   [Exact overlap theorem](../../TDCSG/Supercritical/SharpOverlap.lean)

## Algebraicity

The squared norm $|2-u|^2=1+8\sin^2(\pi/n)$ is algebraic by
the root-of-unity norm result. Solving for the squared sine and
using $\cos^2(\pi/n)=1-\sin^2(\pi/n)$ gives algebraic squared
trigonometric values. The squared contact radius uses their sum
and inverse, so the square-root radius is algebraic. The formula's
algebraicity is proved for every natural order, and the identification
with $U_n$ uses $n\ge629$.
[Algebraicity theorems](../../TDCSG/Supercritical/SharpOverlap.lean)

## Limiting constants

1. The half-angle tends to zero and is eventually nonzero, so the
   limit of $\sin x/x$ gives $n^2t\to\pi^2$. Rationalizing
   $\sqrt{1+8t}-1$ gives denominator tending to two. The upper
   error after rescaling is $4352(n^2t)t\to0$. This squeezes the
   first-radius limit to $4\pi^2$.
2. The necklace formula satisfies
   $N_n^2-1=t(\sec^2 x+16)$ for the eventual range where the
   cosine is positive. Its scaled excess before the square root
   tends to $17\pi^2$. Rationalization divides by a factor
   tending to two. The ratio with $N_n-1$ in the numerator
   therefore tends to $17/8$.
3. The denominator $F_n-1$ is positive in the eventual range.
   The quadratic estimates give an eventual upper bound of
   $10000$ on the ratio with $U_n-1$, as needed for the real
   lower limit. Given $c<17/8$, the convergent polygon ratio
   eventually exceeds $c$. The lower bound $N_n\le U_n$
   transfers the comparison to the overlap ratio and proves its
   lower limit is at least $17/8$ independently of exactness.
   Substituting the eventual equality $U_n=N_n$ then gives
   $n^2(U_n-1)\to17\pi^2/2$. Subtraction gives
   $n^2(U_n-F_n)\to9\pi^2/2$. Division by the scaled first
   excess is valid because its limit $4\pi^2$ is positive.
   Cancelling the positive scale $n^2$ for $n>0$ gives the
   ordinary ratio limit $17/8$.
   [Polygon and first-radius limits](../../TDCSG/Supercritical/EqualGapLimits.lean) ·
   [Exact overlap limits](../../TDCSG/Supercritical/SharpOverlapLimits.lean)

## Public verification

The [supercritical umbrella](../../TDCSG/Supercritical.lean) and
[top-level library](../../TDCSG.lean) expose the six modules through
`import TDCSG`. Lean 4.36.0 completed all 9,506 jobs in
`GIT_ALLOW_PROTOCOL=file caffeinate -i lake build TDCSG` for the
proofs through `1cf181e`. The reviewed modules were lint-clean.
The build replayed eight existing unused-tactic warnings in
`CriticalRadius/Eight` and twelve in `CriticalRadius/Twelve`.
The full test driver last ran at [the large-order review](referee-report-supercritical-large.md#public-verification).

Twenty-five fresh downstream examples with only `import TDCSG`
covered the order-25 first-radius bracket and explicit infinite
zero orbit, the order-seven polygon lower bound, the finite-order gaps
and coexistence at $F_{110}$, the small-chord and geometric entry
theorems, contact at $n=629$ including a rim seed, exclusion below
contact, persistence above contact, algebraicity of the formula
and threshold, the exact union radius, the polygon and first-radius
limits, the preliminary liminf bound, and the three exact overlap
limits.

| Defining module | Theorems |
| --- | ---: |
| CriticalRadius.UniformUpperBound | 3 |
| EqualGap | 4 |
| EqualGapLimits | 3 |
| SharpOverlapGeometry | 1 |
| SharpOverlap | 5 |
| SharpOverlapLimits | 3 |
| Total | 19 |

Each of the 19 public roots matched a `#print axioms` entry and
a declaration of the expected kind in leanexport 3.1.0. The
dependency closure contained 28,451 distinct theorem names, 8,392
definitions, 837 inductive types, 932 constructors and 839 recursors.
Both inventories reported only `propext`, `Classical.choice` and
`Quot.sound`. The empty default kernel accepted the stream through
`leanchecker --from-export`.

## Reproducing the replay

Use the [scale report's replay recipe](referee-report-supercritical-scale.md#reproducing-the-replay)
with this defining-module selector.

```lean
  let selected (m : Name) := [
    `TDCSG.CriticalRadius.UniformUpperBound,
    `TDCSG.Supercritical.EqualGap, `TDCSG.Supercritical.EqualGapLimits,
    `TDCSG.Supercritical.SharpOverlap, `TDCSG.Supercritical.SharpOverlapGeometry,
    `TDCSG.Supercritical.SharpOverlapLimits].contains m
```
