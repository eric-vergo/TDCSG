# When every two-disk orbit becomes dense

Eric Vergo and OpenAI GPT-6.3 Astra

Place the centers at $-1$ and $1$ in the complex plane. A move rotates one **closed**
disk clockwise, fixing points outside it. The left and right turns are $2\pi/m$ and
$2\pi/n$, and both disks have radius $r>0$. The orbit of a seed consists of all points
reached by finite words in the two moves and their inverses.

**For two fivefold turns, every orbit in the union is dense exactly when
$r\ge 2\sqrt{4-\sqrt5}$.** This is also the first radius where every orbit is infinite,
and the first where even one orbit is dense. A single infinite orbit appears earlier.
[The classification in Lean](../TDCSG/Supercritical/FiveEndpoint.lean#L40)
includes all endpoints.

## Four questions, three choices of seed

Let $\varphi=(1+\sqrt5)/2$, $R=\sqrt{3+\varphi}$ and $S=2\sqrt{4-\sqrt5}$.
For order five the answers are the same whether seeds range over the union of the
closed disks, the union of the open disks, or the intersection of the closed disks
(the overlap).

| Question | Lean predicate | Infimum for the closed union | Fivefold answer |
|---|---|---|---|
| Is some orbit infinite? | `HasInfinite` | `firstRadius` | $r\ge R$ |
| Is every orbit infinite? | `AllInfinite` | `superRadius` | $r\ge S$ |
| Is some orbit dense? | `HasDense` | `denseRadius` | $r\ge S$ |
| Is every orbit dense? | `AllDense` | `minimalRadius` | $r\ge S$ |

[The definitions](../TDCSG/Supercritical/Basic.lean#L23) require the seed domain
to be nonempty in each universal question. Only the starting points change.
All moves still include the boundary, and density always means that the orbit closure
contains the entire closed union. Every orbit is [countable](../TDCSG/Supercritical/Obstructions.lean#L63),
so even a dense orbit [misses points](../TDCSG/Supercritical/Obstructions.lean#L87).
The [four infima](../TDCSG/Supercritical/Thresholds.lean#L29) use positive radii.

For $R\le r<S$ the orbit of zero is infinite. At the same radius an open ball
about $i\tan(\pi/5)$ lies in the overlap and consists entirely of finite-orbit
seeds. In particular [coexistence](../TDCSG/Supercritical/Necklace.lean#L345)
already holds at $R$. The exceptional seed at the center of this ball visits
exactly eight points. They form [two pentagons sharing two vertices](../TDCSG/Supercritical/Necklace.lean#L288).
The first further contact of these pentagons with the other disk occurs at $S$.
Since moves include the boundary, the eight-point calculation only applies below $S$.

## Why the fivefold endpoint works

The lower bound comes from the finite orbits above. For the upper bound, call the
union of the two radius-two disks the **core**, and let $K=\{z:|z|\le 1/2\}$.

1. **Reach a triangle.** [Turning toward the other center](../TDCSG/Supercritical/Descent.lean#L78)
   brings every orbit into the core. At radius two every fivefold orbit is finite,
   since $2<R$. Among a core seed's radius-two orbit and its images under negation
   and conjugation, minimize distance to the left center. Turning about that center
   to within $\pi/5$ of the positive real direction preserves the minimum. The real
   part is nonpositive, since otherwise negation would improve it. Conjugation
   puts the point above the real axis. These inequalities give the
   [triangle](../TDCSG/Supercritical/FiveTriangle.lean#L127) with vertices
   $A=-1$, $B=0$, $C=i\tan(\pi/5)$. The symmetries preserve distance to zero,
   and the radius-two paths can be followed at $S$.

2. **Reach the half-unit ball.** Join the three edge midpoints. Each of the four
   smaller triangles has a single path to $K$. Read the words from left to right,
   with $a,b$ the left and right clockwise turns and exponent $-1$ the inverse.

   | Triangle | Word |
   |---|---|
   | Corner at $A$ | $b^{-1}a^{-1}b^{-1}aba$ |
   | Corner at $B$ | Empty word |
   | Corner at $C$ | $baba^{-1}b^{-1}a^{-1}b^{-1}$ |
   | Central triangle | $b^{-1}a^{-1}b^{-1}$ |

   For each word, require the point to lie in the active disk before every turn
   and to end in $K$. These constraints are intersections of inverse images of
   closed balls under rigid motions, hence convex. Lean checks the three vertices
   of each triangle by exact arithmetic in the fifth roots of unity.
   [The certificate](../TDCSG/Supercritical/FiveCover.lean#L167) and
   [symmetry reduction](../TDCSG/Supercritical/FiveExact.lean#L46) give a point
   of $K$ in the original orbit.

3. **Infinitude.** The radius increment $S-R$ is strictly greater than $1/2$.
   Moving a seed by distance $d$ and increasing the radius by $d$ preserves
   [infinitude](../TDCSG/CriticalRadius/SeedThreshold.lean#L35).
   Apply this at zero and $R$. Every point of $K$ has infinite orbit at $S$,
   proving [the exact supercritical radius](../TDCSG/Supercritical/FiveExact.lean#L66).

4. **Density.** The critical fivefold chord supplies small translations in two
   independent directions. Its endpoint orbit accumulates at zero. With the
   margin $S-R>1/2$, every seed in $K$ can approximate all of $K$ using
   [strictly interior turns](../TDCSG/Supercritical/FiveCore.lean#L33).
   A path into $K$ may touch a rim, so reversing it on an orbit closure requires
   care. A dense set of seeds avoids every circle of radius $S$ with algebraic
   center. Pulling back any rim contact along a finite word would put such a seed
   on one of those circles. Consequently these seeds reach $K$ by paths valid at
   a strictly smaller radius. Those paths reverse on the closure. Closedness
   gives the whole core, and descent gives the entire union.
   See [transfer from a reachable region](../TDCSG/Supercritical/CoreTransfer.lean#L37)
   and [density at contact](../TDCSG/Supercritical/FiveEndpoint.lean#L28).

## Different orders

Assume $m,n\ge3$ and $L=\operatorname{lcm}(m,n)$ is five or at least seven.
These are the [admissible pairs](../TDCSG/Supercritical/Existence.lean#L26).
Write $F$ for `firstRadius` and $T$ for `superRadius`.

* $1<F\le T$ and $T\ge2$. [Existence of an infinite orbit](../TDCSG/Supercritical/FirstRadius.lean#L88)
  holds exactly for $r\ge F$ in each domain. At equal orders $F$ is the
  [critical radius](../TDCSG/Supercritical/Thresholds.lean#L66). Throughout any
  [gap](../TDCSG/Supercritical/FirstRadius.lean#L99) $F\le r<T$ there is also
  an open ball of seeds with finite orbits in the open union.
* Infinitude of every orbit holds exactly for $r\ge T$ on the
  [closed and open unions](../TDCSG/Supercritical/Thresholds.lean#L147).
  Below two each disk center stays fixed. For $r\ge2$ every orbit meets the
  overlap, so [the same test](../TDCSG/Supercritical/Domains.lean#L221) works there.
* [A single dense orbit](../TDCSG/Supercritical/Stability.lean#L117) forces
  every orbit in the closed union to be infinite. The two density questions have
  [the same infimum](../TDCSG/Supercritical/Equality.lean#L46) $T$.
  At $r>T$ every orbit is dense. Both density predicates transfer between
  [all three seed domains](../TDCSG/Supercritical/Domains.lean#L161).

To see why $T$ is finite, set $q=\exp(-2\pi i/L)$ and take $u=-q^2$ for $L=5$
and $u=q$ otherwise. Then $0<|1-u|<1$. A sufficient radius for all four
properties on all three domains is

$$
29+\frac{8}{1-|1-u|}.
$$

The [translation construction](../TDCSG/Supercritical/Translations.lean#L124)
produces a nonzero vector and its rotations. Subtracting a rotated copy multiplies
the step size by $|1-u|$. The sum of these shrinking step sizes bounds the radial
margin needed for [arbitrary precision](../TDCSG/Supercritical/TranslationContraction.lean#L56).
Choosing directions toward a target then gives [density on the core](../TDCSG/Supercritical/TranslationDensity.lean#L61)
and the [explicit bound](../TDCSG/Supercritical/Existence.lean#L64).

Three further comparisons give more information for specific orders.

* For equal orders [eight, ten and twelve](../TDCSG/Supercritical/OtherOrders.lean#L29)
  the first radius is strictly less than two. Hence $F<T$ in each case.
* If both orders are positive multiples of five, [density holds at every radius
  at least $S$](../TDCSG/Supercritical/OtherOrders.lean#L87). Taking powers recovers
  both fivefold turns, so the larger orders can only enlarge the orbits. This
  gives an upper bound for pairs such as $(10,15)$.
* For an admissible pair with either order three,
  [$T\ge2\sqrt3$](../TDCSG/Supercritical/OtherOrders.lean#L136). The other center
  and its images under the third-turn rotation form an equilateral triangle.
  Below this bound the other disk misses both of the rotated vertices.

The sharper implication from universal infinitude at $r$ to
[universal density at $s>r$](../TDCSG/Supercritical/Density.lean#L61) uses only
the extra margin. Infinitely many reachable points fit into a bounded region,
and paths have finitely many linear parts. Pairs of close endpoints with identical
linear parts supply [arbitrarily short translations](../TDCSG/Supercritical/LocalShifts.lean#L132)
on one neighborhood. Passing to a limiting direction gives short parallel segments
on the boundary of an orbit closure. A second independent direction would fill an
open set in this boundary. Thus the segments [continue to full chords](../TDCSG/Supercritical/FrontierChords.lean#L81).
A chord meeting the open core can be rotated to force
[a crossing](../TDCSG/Supercritical/ChordGeometry.lean#L241), contradicting
parallelism. Since each orbit reaches the connected core, its closure contains it.
[Further geometric details and literature](supercritical-literature.md) explain
the role of the extra margin.

If either generator is a half-turn, a pair near opposite ends of its vertical
diameter stays outside the other disk. This [obstructs universal infinitude](../TDCSG/Supercritical/Obstructions.lean#L175)
even on the open union. For $L\in\{1,2,3,4,6\}$ the
[group is finite](../TDCSG/Finiteness.lean#L325) at every radius.

## Rescaling, spin parameters and the universal representation

For distinct physical centers $a,b$ at distance $d$, normalize a physical radius
$\rho$ to $r=2\rho/d$. The [three domains](../TDCSG/Supercritical/Family.lean#L62)
and [four predicates](../TDCSG/Supercritical/Family.lean#L119) transform together.
Multiply every normalized threshold by $d/2$ for the
[physical threshold](../TDCSG/Supercritical/FamilyThresholds.lean#L51).
The [spin formulation](../TDCSG/Supercritical/FamilyThresholds.lean#L94)
restricts the four corresponding sets of universal parameters to fixed turn orders.

If the radii differ, the [normalized finite-order family](../TDCSG/Family/Universal.lean#L102)
has two continuous ratios $2\rho_1/d,2\rho_2/d$ and two discrete orders $m,n$.
The thresholds above follow the equal-radius line. The larger spin family allows
arbitrary rotation angles. Each complex parameter $w$ gives radius $|w|^2$ and,
for $w\ne0$, rotation multiplier $(w/|w|)^2$. The finite-order encoding is
$w=\sqrt r\exp(-\pi i/n)$ for positive order $n$.

At a fixed center $c$, [real parameters give precisely the identity](../TDCSG/Supercritical/Universal.lean#L44).
Otherwise the rightmost moving point is $c+|w|^2$, and its image is $c+w^2$.
Thus a nonidentity turn determines $w$ up to sign. Apply the rule independently
on the left and right to [compare ordered generators](../TDCSG/Supercritical/Universal.lean#L103).
This comparison fixes the coordinates and the generator labels. It leaves abstract
group isomorphism as a separate question.

The [universal representation](../TDCSG/Family/UniversalLinear.lean#L47) acts on
finitely supported complex vectors with one basis vector for each parameter pair
and point of the plane. Fix the parameters and start from the basis vector at a
seed. The span of all its images, called its cyclic span, has one independent
basis vector per reachable point. For an admissible encoded pair at $r\ge0$,
[some seed in the closed union](../TDCSG/Supercritical/Universal.lean#L113)
has an infinite-dimensional cyclic span exactly when $r\ge F$.
[Every seed there](../TDCSG/Supercritical/Universal.lean#L121) has one exactly
when $r\ge T$. The [fivefold slice](../TDCSG/Supercritical/Universal.lean#L131)
gives the distinct values $R$ and $S$ above.

## Open questions

1. For general admissible orders, does one orbit become dense at $T$ itself?
   Does every orbit? The proof using an extra margin leaves both questions open
   in general. The fivefold argument settles both at its endpoint.
2. For $1<r<2$, can every overlap seed have infinite orbit for some other
   admissible pair? The centers need not lie in the overlap. The overlap condition
   [attains its own infimum](../TDCSG/Supercritical/Domains.lean#L278), but
   the comparison with $T$ below two needs a separate argument.
3. For which other orders is the first extra contact of the two regular polygons
   the exact threshold? A natural test is to seek a finite triangle cover reaching
   a region of known density.

## Local verification

The Lean targets below built locally with the pinned toolchain.

```sh
lake build TDCSG.Supercritical.FiveEndpoint TDCSG.Supercritical.FirstRadius TDCSG.Supercritical.FamilyThresholds
lake build TDCSG.Supercritical.Universal
```

Lean's `#print axioms` for `five_properties_iff`, `allDense_necklaceRadius_five`,
`superRadius_five`, `common_threshold`, `ordered_generators_eq_iff` and
`five_cyclicSpan_thresholds` reported only `propext`,
`Classical.choice` and `Quot.sound`. The [mixed-order referee report](proofs/referee-report-supercritical-orders.md)
records additional checks, including empty and tangent overlaps.
The checks concern the local Lean library.
The published blueprint and the comparator challenge track their own revisions
and statements.
