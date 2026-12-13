# Referee report on the order-seven endpoint

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Reviewed the order-seven changes from `1469cf7` through `578ae1d`.
The two turns have order seven. Put $q=i\tan(\pi/7)$ and
$N=\sqrt{\sec^2(\pi/7)+16\sin^2(\pi/7)}$. Universal infinitude and the two
density predicates hold exactly for $r\ge N$ on the closed union, open union
and closed overlap. Density concerns the entire closed union. The
threshold is algebraic. The first radius with an infinite orbit satisfies
$F_7\le1.623576155885<2<N$. Its exact value and algebraicity remain open.
[Infinitude and density article](../supercritical-radii.md#the-order-seven-endpoint) ·
[Closed endpoint guide](supercritical-seven-exact.md) ·
[Strict endpoint guide](continuation-seven.md)

## Sector reduction and word certificate

1. For an equal order $n\ge6$, the set of squared left distances in
   the symmetrized orbit inside the left disk is nonempty and bounded below.
   Even for an infinite orbit it has a member strictly within one of its
   infimum. The nearest left power keeps that squared distance unchanged.
   The squared distances to the left and right centers differ by four times
   the real coordinate. A coordinate greater than $1/4$ would put the point
   inside the right disk and give a forbidden improvement by negation.
   Conjugation makes the imaginary coordinate nonnegative. If the point
   still overshoots the right-hand triangle, it is in the right disk and a
   counterclockwise right turn followed by reflection puts it in the triangle.
   The coordinate inequalities use $\cos(2\pi/n)\ge1/2$. These symmetries
   preserve both membership in the symmetrized orbit and endpoint norm.
   [Sector reduction](../../TDCSG/Supercritical/SevenTriangle.lean)
2. Write a triangle point as $x+yq$ with $x,y\ge0$ and $x+y\le1$.
   The four pieces first split at $x=y$, then at $4x+2y=3$ on the side
   $y\le x$ and $y=3x$ on the side $x\le y$. The resulting formulas for
   the barycentric coefficients are nonnegative, sum to one and reconstruct
   the original point. The vertices below are given by their $(x,y)$
   coordinates. Lowercase denotes clockwise turns and uppercase inverses.

   | Vertices | Word in application order | Largest squared turn distance at vertices | Largest squared endpoint norm at vertices |
   | --- | --- | ---: | ---: |
   | $(0,0),(3/4,0),(1/2,1/2)$ | `babABA` | $<3.815$ | $<0.184$ |
   | $(1,0),(1/2,1/2),(3/4,0)$ | `babba` | $4$ | $<0.152$ |
   | $(1/2,1/2),(1/4,3/4),(0,0)$ | `bab` | $<3.953$ | $<0.169$ |
   | $(1/4,3/4),(0,0),(0,1)$ | `ABAABA` | $N^2$ | $<0.161$ |

   A separate rational computation checked all 60 disk tests and all 12
   endpoint tests, including vertex occurrences shared between triangles.
   For the computation, represent a point as a polynomial in
   $\zeta=e^{2\pi i/7}$, with powers taken modulo seven. Use
   $q=\zeta-\zeta^2+\zeta^3-\zeta^4+\zeta^5-\zeta^6$. For a turn about $c$,
   replace $z$ by $c+\zeta^j(z-c)$ with $j=-1$ clockwise and $j=1$ inverse.
   To compute the squared norm, multiply the polynomial by its conjugate,
   then reduce the symmetric coefficients using
   $\theta=\zeta+\zeta^{-1}$ and $\theta^3+\theta^2-2\theta-1=0$.
   The certified interval for $\theta$ bounds the resulting quadratics.
   For the last word at $q$, the second disk test has the exact polynomial
   $4\theta^2-8\theta+8=N^2$. The radius-two test for $1$ in the second word
   also attains its radius. Each other test below the full radius was
   bounded by $4$ or, for the remaining tests at $q$, by $N^2$.
   All endpoint norms are at most $43/100$.
   [Vertex certificates](../../TDCSG/Supercritical/SevenCover.lean) ·
   [Radius identity](../../TDCSG/Supercritical/SevenCoverBounds.lean)
3. A fixed word imposes one closed-disk condition at each intermediate
   point of an affine path and one closed-ball condition at the target.
   These conditions interpolate with the seed and the radius. The
   certificates at vertices other than $q$ use radius two, while the
   certificate at $q$ uses $N$. Because $2<N$, equality in the interpolated
   radius can occur only at $q$. For an open-union seed the sector reduction
   itself can run at a smaller radius. If the symmetrized orbit reaches
   $q$ at that radius then the strict orbit reaches $q$, since the two
   reflected corners are already joined at radius two. Otherwise both
   reduction and covering can be followed at a common radius less than
   $N$.
   [Four triangles and interpolation](supercritical-seven-cover.md)

## Scaled model, central density and the closed endpoint

1. The shifted-pair certificate gives a realization at radius
   $a=1.623576155885$ of a nonzero scaled right turn of radius
   $A=1.623576492$. The point $1+A$ is moved. Its scaled image must lie in
   the physical union because every element of the physical group fixes
   the exterior. The norm bound $|C|(1+A)\le1+a$ gives $0<|C|<1$.
   Negation supplies the left turn. Simulating only the active model turns
   proves $C O_a(x)\subseteq C O_A(x)\subseteq O_a(Cx)$ for every seed.
   Finite periods give invariance under inverse turns as well.
   [Shifted pair](../../TDCSG/Physics/Seven.lean) ·
   [Origin transfer](../../TDCSG/Supercritical/SevenOrigin.lean)
2. The initial closure contains a ball and multiplying by $C$ is a
   homeomorphism. The closures for seeds $C^k p$ therefore have interior
   and their orbits are infinite. Closedness of the infinite-seed set
   gives infinitude at zero. Absence of arbitrarily short independent
   frame shifts would put each such closure in finitely many lines.
   A small circle inside an open ball gives the contradiction, since it
   is infinite and meets each line in at most two points. At any larger
   radius the shifts transfer to zero by choosing $C^k p$ within the
   radius increment. The strict-orbit closure theorem uses strict
   membership of the starting seed in the central ball of the full
   increment and permits target points on its boundary. At $N$, even
   the outer edge of the ball of radius $43/100$ lies in the strict
   starting region by $a+43/100<N$.
   [Frame and central ball](../../TDCSG/Supercritical/SevenOrigin.lean) ·
   [Positive margin](../../TDCSG/Supercritical/SevenCoverBounds.lean)
3. Every closed-union seed reaches the central disk. The transfer to
   the whole union uses a dense set of seeds with no rim contacts and
   reverses paths on orbit closures only when the path has a smaller
   admissible radius. This includes both disk rims in the final density
   assertion by closedness and descent. Below $N$, the lower bound on
   the overlap threshold and the equality $T=\max(2,U)$ exclude universal
   infinitude. A dense orbit would imply universal infinitude in the
   closed union. At all positive radii the three seed-domain statements
   use the nonempty-domain condition for universal properties. They keep
   the earlier first-radius threshold separate from the three at $N$.
   [Closed endpoint statements](../../TDCSG/Supercritical/SevenExact.lean) ·
   [Transfer from a common region](../../TDCSG/Supercritical/CoreTransfer.lean)

## Exactly twelve strict exceptions

1. At $N$ a strict orbit is the union of the closed orbits at smaller
   radii. From the half-step secant $\sec(\pi/n)$ up to but excluding
   polygon contact, the closed corner orbit at any order $n\ge5$ is two
   reflected regular polygons sharing two vertices. Any smaller radius
   can be increased to the maximum of itself and the secant, still below
   contact. Therefore the strict corner orbit at contact is exactly those
   polygons and has $2n-2$ distinct points. Each vertex lies at the secant
   distance from its own center, strictly less than contact. At seven
   this gives all twelve points in the open union, including vertices
   that lie on the opposite rim.
   [Strict orbit cardinality and domain](../../TDCSG/Continuation/Seven.lean)
2. An open-union seed outside those twelve reaches the central ball by
   strict moves. From the central ball, a generic seed whose strict and
   closed orbits agree supplies a dense orbit in the strict orbit closure.
   The already proved closed endpoint density is used here. A seed at one
   of the twelve has the finite strict corner orbit, and all nearby
   distinct seeds are outside that finite set and inside the open union.
   Outside the open union strict moves fix the seed. In particular a
   boundary seed of the closed union can have a singleton strict orbit
   while its closed orbit is dense.
   [Strict classification and nearby seeds](../../TDCSG/Continuation/Seven.lean)

## Public verification

The [supercritical umbrella](../../TDCSG/Supercritical.lean) and
[continuation umbrella](../../TDCSG/Continuation.lean) expose the results
through `import TDCSG`. Lean 4.36.0 completed 9,518 jobs for
`GIT_ALLOW_PROTOCOL=file caffeinate -i lake build TDCSG`. The six reviewed
modules built with no lint warnings. The build replayed eight existing
diagnostics in `CriticalRadius/Eight` and twelve in `CriticalRadius/Twelve`.
The scoped heartbeat setting for the vertex checks now has an explanatory
comment.

`GIT_ALLOW_PROTOCOL=file caffeinate -i lake test` passed all 4,654 orbit
engine checks. PILean checked 16 animations with no engine errors and no
label gaps below three pixels.

Twenty-eight fresh examples with only `import TDCSG` checked the positive
central margin, the four algebraic thresholds and the earlier first-radius
bound, all four predicates at the endpoint on each of the three domains,
infinitude without universal infinitude or density at radius two, density
above contact, and the tangent overlap obstruction. The path and local
checks used the exceptional upper corner, the right center with a smaller
radius, both ends of the central ball diameter, and the generic scaling
theorem instantiated with the physical certificate. The strict checks
counted the twelve open-union exceptions, identified the reflected corner
and the radius-two orbit, checked strict density off the exceptional set
and on a punctured neighborhood of the corner, and compared the singleton
strict orbit with the dense closed orbit at the left rim of the union.

| Defining module | Theorems | Definitions |
| --- | ---: | ---: |
| Continuation.Seven | 10 | 1 |
| SevenCover | 2 | 0 |
| SevenCoverBounds | 3 | 0 |
| SevenExact | 13 | 0 |
| SevenOrigin | 3 | 0 |
| SevenTriangle | 3 | 0 |
| Total | 34 | 1 |

All 35 public roots matched a `#print axioms` entry and a declaration of
the correct kind in the leanexport 3.1.0 stream. The dependency closure
contained 29,410 distinct theorem names, 8,711 definitions, 848 inductive
types, 947 constructors and 850 recursors. The two inventories contained
only `propext`, `Classical.choice` and `Quot.sound`. The empty default
kernel accepted the stream through `leanchecker --from-export`.

## Reproducing the replay

Use the [wall replay recipe](referee-report-walls-orbit.md#reproducing-the-replay)
and its [declaration-kind decoder](referee-report-walls-star.md#reproducing-the-replay).
Remove the theorem-only filter and use this selector.

```lean
  let selected (m : Name) := [
    `TDCSG.Continuation.Seven, `TDCSG.Supercritical.SevenCover,
    `TDCSG.Supercritical.SevenCoverBounds, `TDCSG.Supercritical.SevenExact,
    `TDCSG.Supercritical.SevenOrigin, `TDCSG.Supercritical.SevenTriangle].contains m
```
