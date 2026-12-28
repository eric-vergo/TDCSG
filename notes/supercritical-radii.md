# When every two-disk orbit becomes dense

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../LICENSE)

Place the centers at $-1$ and $1$ in the complex plane. A move rotates one **closed**
disk clockwise, fixing points outside it. The left and right turns are $2\pi/m$ and
$2\pi/n$, and both disks have radius $r>0$. The orbit of a seed consists of all points
reached by finite words in the two moves and their inverses.

**For two fivefold turns, every orbit in the union is dense exactly when
$r\ge 2\sqrt{4-\sqrt5}$.** This is also the first radius where every orbit is infinite,
and the first where even one orbit is dense. A single infinite orbit appears earlier.
[The classification in Lean](../TDCSG/Supercritical/FiveEndpoint.lean#L40)
includes all endpoints. At order seven, the two density thresholds and the overlap
and union infinitude thresholds also coincide at an exact polygon-contact radius.
[Order seven](#the-order-seven-endpoint)
At order ten every active orbit is dense in the active core from the
overlap threshold onward, and every union orbit is dense from radius two
onward, including both endpoints.
[Order ten](#the-order-ten-density-endpoints)
For every admissible equal order from eight on, closed-union density
starts at two, including equality. For unequal orders the same conclusion
holds whenever the overlap threshold is strictly below two.
[Equal-order classification](#the-attained-threshold-at-equal-orders) ·
[The radius-two endpoint](#density-from-the-two-annuli)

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

## The order-seven endpoint

With two turns of order seven, universal infinitude and both density
properties hold on all three seed domains exactly when

$$
r\ge N_7=\sqrt{\sec^2(\pi/7)+16\sin^2(\pi/7)}.
$$

The overlap and union thresholds are both algebraic and equal to $N_7$.
At equality every closed-union orbit is dense. The first infinite-orbit
radius $F_7$ satisfies $1.621<F_7\le B=1.623576155884372<2<N_7$.
The lower bound traps every legal switch from a circular boundary sector
at $r=1.621$ using 61 closed subarcs with kernel-checked integer
certificates. For 35 subarcs, the certificate reuses a verified switch
table by pulling seeds back through one of its affine rows.
At $B$, one [scaled copy](../TDCSG/CriticalRadius/RotationCentresSeven.lean)
provides infinitely many centres of legal rotations and an infinite
orbit at zero. The [endpoint argument](../scripts/continuation/StrictReturnEndpoint.lean)
also gives an infinite strict orbit there. For every $s>B$,
zero supports arbitrarily small
all-phase tracks for every irrational slope in $(0,1)$ in the real
seventh cyclotomic subfield. The strict inequality is essential to
this proof.

At $1.6235761558844$, a [palindromic construction](../TDCSG/CriticalRadius/RestrictedCycleSeven.lean)
replaces each folded switch. Its endpoints shrink
toward the folded image of zero while all intermediate tests fit the
same disk. After cancelling immediate reversals, overlapping pairs
and the direction of the next gap determine the reduced word.
A second route uses shorter arcs between marks. The written limit
proof gives infinite range for both words at the same bound.
The local density argument below uses a slightly larger radius.
The exact value and algebraicity of $F_7$ remain open.
[Frontier certificate](proofs/seven-frontier.md) ·
[Palindromic replacements](proofs/critical-restricted-cycle.md) ·
[Independent review](proofs/referee-report-restricted-cycle.md) ·
[Reduced words and mixed triples](proofs/critical-reduced-pair.md) ·
[Independent review of both routes](proofs/referee-report-triples-memory.md) ·
[Order-seven classification](../TDCSG/Supercritical/SevenExact.lean) ·
[Proof guide](proofs/supercritical-seven-exact.md)

![The twelve strict-orbit vertices and the closed two-turn escape at order-seven contact](figures/radii/01-necklace.svg)

1. **Reach a triangle.** Choose a point whose squared distance to the left
   center is within one unit of the infimum over the symmetrized orbit in
   the left disk. A nearest power turns it toward the positive real axis
   without changing that distance. If its real part exceeded $1/4$, negation
   would reduce the squared distance to the left center by more than one.
   Conjugation and, where necessary, one more turn then give a representative
   in the triangle with vertices $0$, $1$ and $q=i\tan(\pi/7)$. The argument
   uses an infimum, so it applies to infinite orbits.
   [Sector reduction](../TDCSG/Supercritical/SevenTriangle.lean)
2. **Reach the central disk.** Write $P=3/4$, $M=(1+q)/2$ and
   $L=(1+3q)/4$. In the table $a,b$ are the left and right clockwise
   turns, and words are read from left to right.

   | Triangle | Word |
   | --- | --- |
   | $0,P,M$ | $baba^{-1}b^{-1}a^{-1}$ |
   | $1,M,P$ | $babba$ |
   | $M,L,0$ | $bab$ |
   | $L,0,q$ | $a^{-1}b^{-1}a^{-1}a^{-1}b^{-1}a^{-1}$ |

   Exact arithmetic in the seventh roots of unity verifies the words at
   the vertices. The disk constraints interpolate with the seed and the
   radius, so they hold on all four triangles. Apart from $q$ the vertex
   checks work at radius two. At $q$ the second turn of its word tests
   exactly at radius $N_7$. Every seed reaches $|z|\le43/100$ at contact.
   [Four-triangle certificate](proofs/supercritical-seven-cover.md)
3. **Fill the central disk.** The shifted-pair certificate realizes a
   scaled copy of a slightly larger model inside the system at
   $a_0=1.623576155885$. The scale has modulus less than one. Repeated
   scaling sends a seed with orbit closure of nonempty interior toward
   zero, and closedness of the set of infinite-orbit seeds gives infinitude
   at zero. With extra radius, two independent families of arbitrarily
   small translations also transfer to zero. The resulting local density
   covers $|z|\le43/100$, since $a_0+43/100<N_7$.
   [Scaled model and local density](../TDCSG/Supercritical/SevenOrigin.lean)
4. **Get the exact endpoint.** The overlap contains a finite polygon orbit
   below contact whenever $r>\sec(\pi/7)$. Through that secant all orbits
   are finite. At $N_7$, the shared central region gives density throughout
   the union. A dense set of targets admits paths without rim contacts,
   so those paths can be reversed on the orbit closure. Persistence
   gives density at every larger radius.
   [Endpoint and transfer](../TDCSG/Supercritical/SevenExact.lean)

![Four source triangles and their images inside the central ball, with the second test from the upper corner at contact](figures/radii/02-cover.svg)

At $N_7$, strict interior turns leave the twelve vertices of the two
heptagons in a single finite orbit. All twelve belong to the open union,
and every other seed there has strict orbit closure equal to the closed
union. A seed outside the open union is fixed under strict turns. The
closed-disk orbit is dense even at each of the twelve vertices and at
seeds on the boundary of the union.
[Strict endpoint classification](../TDCSG/Continuation/Seven.lean) ·
[Independent review](proofs/referee-report-supercritical-seven.md) ·
[Radius plates and reproduction](figures/radii/README.md)

## Different orders

Assume $m,n\ge3$ and $L=\operatorname{lcm}(m,n)$ is five or at least seven.
These are the [admissible pairs](../TDCSG/Supercritical/Existence.lean#L26).
Write $F$ for `firstRadius` and $T$ for `superRadius`.

* $1<F\le T$ and $T\ge2$. [Existence of an infinite orbit](../TDCSG/Supercritical/FirstRadius.lean#L93)
  holds exactly for $r\ge F$ in each domain. At equal orders $F$ is the
  [critical radius](../TDCSG/Supercritical/Thresholds.lean#L66). Throughout any
  [gap](../TDCSG/Supercritical/FirstRadius.lean#L104) $F\le r<T$ there is also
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

### One half-turn

Take $n\ge3$ with $n\notin\{3,4,6\}$, and write $F_{a,b}$ for the first
common radius with an infinite orbit of orders $a,b$. The [signed
lift and projection](proofs/capacity-synthesis.md#a-half-turn-doubles-the-first-radius)
give
$$
F_{2,n}=F_{n,2}=2F_{n,n}.
$$
All three endpoints work. For instance, for $(2,5)$ the left center
has an infinite orbit at $2\sqrt{3+\varphi}$. The finite pair above
still exists at this radius.

There is also an unequal-radius criterion. Give the half-turn disk
radius $h\ge0$ and the other disk radius $2s$ with $s>0$. Projection
gives finiteness for every $h$ if $s<F_{n,n}$. When $h^2+4\ge4s^2$,
infinitude holds exactly for $s\ge F_{n,n}$. The lift changes signs
only where the two equal disks overlap, and the inequality makes
these sign changes legal. Whether every one of these changes is
necessary remains open. [Lean proof](../TDCSG/Tensor/CapacitySynthesisMixed.lean)
· [Endpoint checks](../scripts/tensor/CapacitySynthesis.lean)

At the [unequal fivefold endpoint](../scripts/reviews/CapacitySynthesisReview.lean),
$h=2\sqrt{2+\varphi}$ and $2s=2\sqrt{3+\varphi}$ for the golden ratio
$\varphi$, the signed lifts of zero attain the minimum width for each
$k\ge2$. The lifts of some open ball in the lens have finite orbits.
With both radii $2s$, the one-dimensional Hausdorff measure of regular
seeds working arbitrarily close from below is at least $1/20$ even
after any given countable collection of circles is removed.

### A register interpretation

For any orders and radii, a [single infinite orbit](proofs/capacity-synthesis.md)
supplies the geometric support for every finite logical dimension with
exact recovery from one known qubit loss. In the affine partition model
the least cost for dimension $k\ge2$ is $2k$ qubits on $8k$ distinct
orbit points. Finite orbits have bounded capacity. Thus the first
and universal infinitude thresholds also govern whether one or every
seed can supply arbitrarily large registers. The choice of grouping,
encoding amplitudes and decoding operations is external.

## Approaching the first radius by finite frame counts

For every admissible pair let $R_k$ be the least common closed radius
at which one seed admits at least $k+2$ distinct affine maps
$z\mapsto uz+b$ along active paths. Two such maps can agree at the seed.
These [finite thresholds](proofs/critical-projection-height.md) are
algebraic and increase weakly to $F$. Every one is strictly smaller.
With $e=\varphi(L)/2-1$ for Euler's totient and $B\ge F$,

$$
F-R_k\ge\frac{1}{48 B^3(6[2(4L+1)]^4)^e(k+1)^{4e}}.
$$

At $F$ an infinite path of distinct frames exists. In every block of
$k+1$ turns, some turn acts on a point at distance at least $R_k$
from its rotation center. Otherwise the block could be replayed at a smaller
radius while retaining all $k+2$ frames. Too thin an annulus would
put infinitely many distinct pulled-back tests on a single circle,
contradicting finiteness for cyclotomic integers. This controls the
approximation rate while leaving algebraicity of the limit open in
general.
[Gap proof](proofs/critical-mixed-frame-gap.md) ·
[Lean estimates](../TDCSG/CriticalRadius/MixedFrameGap.lean) ·
[Independent review](proofs/referee-report-tuples-mixed-gap.md)

Each window has a minimum disk supported by at most three of
its pulled-back tests. At $F$ the centers of these disks tend
to the ray's seed as the window length grows. A subsequence of
supports converges to a triple on the critical rim. Two occurrences
of the same active disk choices have starting sites within
$2\sqrt{F^2-R_k^2}$ when the common block has $k+1$ turns.
[Supporting triples and itinerary recovery](proofs/critical-active-triples.md) ·
[Independent review](proofs/referee-report-resonance-triples.md)

There is also a polynomial **upper** bound. Take
$L=\operatorname{lcm}(m,n)$, $B\ge\max(2,F)$, $C=L(1+12B)^2$
and $D=C(4(4C)^2)^{2e}$. For $k+2>D$ Lean proves

$$
 F-R_k\le4\left(\frac{D}{k+2}\right)^{1/(8e)}.
$$

The key test works at one seed. More than $D h^{8e}$ active frames
at $r\le B$ imply an infinite orbit at that seed at $r+3/h$ for
$h\ge1$. A written proof counts parallel lines within each grid
cell and improves the exponent to $1/(4e)$ with a different constant.
At order seven these exponents are $1/16$ and $1/8$, respectively.
Lean recovers $F$ and $U$ as the minimum and maximum of the seed
threshold on one fixed lens. A three-block test determines the seed set
used to define its radius. With $B\ge\max(2,U)$ the finite-frame
errors for $F$, $U$ and $T=\max(2,U)$ are all at most $3/h$ when
$k+2>D h^{8e}$. The proof of polynomial work in reciprocal tolerance
at fixed orders is written.
[Fixed lens](proofs/critical-fixed-lens.md) ·
[Independent review](proofs/referee-report-tangent-lens.md) ·
[Frame bound and algorithms](proofs/critical-frame-rate.md) ·
[Lean modulus](../TDCSG/CriticalRadius/FrameRate.lean) ·
[Independent review and mixed example](proofs/referee-report-frame-zoom.md)

The square of the fixed-lens radius lies in the common rotation field.
For $N=\operatorname{lcm}(m,n)$, the boundary-free minimizing seeds
strictly inside the overlap at $F$ have Hausdorff measure at least
$1/(2N)$ at exponent $1/(\varphi(N)/2-1)$. If $U^2$ is outside the
rotation field, the same bound holds for boundary-free local maxima
at $U$. Both bounds allow deleting any prescribed countable family
of circles and use Hausdorff measure defined by sums of diameter powers.
[Critical orbit measure](proofs/critical-orbit-dimension.md) ·
[Independent review](proofs/referee-report-dimension-crop.md)

## The overlap endpoints at orders eight, ten and twelve

Write $F_n=F(n,n)$ for the first infinite-orbit radius and $U_n=U(n,n)$
for universal infinitude on the closed overlap at equal order $n$.

| $n$ | $F_n$ | $U_n$ |
|---|---|---|
| 8 | $\sqrt{10-5\sqrt2}$ | $N_8=\sqrt{12-6\sqrt2}$ |
| 10 | $\sqrt{4-\varphi}$ | $\sqrt{34-14\sqrt5}$ |
| 12 | $\sqrt{40-22\sqrt3}$ | $\sqrt{44-24\sqrt3}$ |

Each row satisfies $F_n<U_n<2$. Universal infinitude on the closed
union, existence of a dense orbit there and density of every union orbit
all begin at $T_n=2$, including equality. All five thresholds in each
row are algebraic over $\mathbb Q$.
[Small-order threshold theorems](../TDCSG/Supercritical/SmallOrderAlgebraicity.lean) ·
[Attained density](../TDCSG/Supercritical/AnnulusDensity.lean)

The upper proofs reduce any hypothetical finite overlap orbit to a
first-quadrant point of minimum norm among its overlap points, allowing
the two disk symmetries. A counterclockwise right turn would reduce
the norm and stay in the overlap if it reduced the real coordinate.
This bounds the imaginary coordinate of the minimum and reduces the
problem to a sector. A word routes each part of the sector to a
neighborhood of a seed already known to have infinite orbit at smaller
radius. The extra radius transports infinitude to the routed seed.

- At eight, the irrational suspension return supplies a whole chord of
  infinite seeds. Three closed strips route to two rectangles around
  the reflected chord segments. The necklace obstruction supplies the
  matching lower bound. [Three-strip proof guide](proofs/supercritical-eight-cover.md)
- At ten, thirteen closed triangles route to two rectangles around the
  critical chord and its reflection. All eight rim ties in the vertex
  tests occur at the axial seed $\sqrt5-2$. This attains the matching
  three-polygon lower bound. The thresholds satisfy $\varphi U_{10}=T_5$.
  [Thirteen-triangle proof guide](proofs/supercritical-ten-cover.md)
- At twelve, ten closed triangles route to balls of radius $179/1000$
  around symmetry images of the known infinite seed. The first escape
  radius of the three-polygon trap supplies the matching lower bound. [Ten-triangle proof guide](proofs/supercritical-twelve-cover.md)

The finite polygon configurations at orders ten and twelve extend past
necklace contact. They give
$N_{10}<U_{10}$ and $N_{12}<U_{12}$.
The trap proof applies below each radical. At the radical an additional
switch reaches the opposite disk rim. The covers prove universal
infinitude on the closed overlap at each contact radius.
[Polygon traps and exact engine examples](proofs/supercritical-polygon-trap.md)

## Density from the two annuli

For any admissible pair with $U<2$, every orbit in the closed union is
dense there at $r=2$. The radii where some orbit is dense and where
every orbit is dense are both the closed ray $[2,\infty)$. At $r=2$,
strict interior turns give dense orbits in the full closed union for
every noncentral seed in the open union. Both centres and every point
outside the open union have singleton strict orbits.

At orders eight and twelve, every orbit from the active core $K_r$
has closure $K_r$ for $U<r\le2$. In the same range an infinite strict
orbit also has closure $K_r$. Above $U$, strict infinitude is equivalent
to membership in some $K_s$ with $s<r$. The point and line transfer
bounds include $r=U$ at these orders. The frontier argument uses
infinitude at a smaller radius to obtain local translations, leaving
core density at $U$ open.
[Annulus proof guide](proofs/supercritical-annulus-density.md) ·
[Independent review](proofs/referee-report-supercritical-annulus.md)

## The attained threshold at equal orders

Let $U_n$ be the universal infinitude threshold on the closed overlap.
At every equal order $n\ge8$, a cyclotomic height bound gives $U_n\le1.98$.
In the chart at $c=\pm1$ with physical coordinate $c(1-y)$, two legal
turns take $y$ to $2u-y$ in the opposite chart, where $u^n=1$. A
finite overlap orbit gives a nonempty finite set of chart coordinates
in an annulus. An additive functional whose absolute value can
always increase along these switches excludes that finite set.
Orders nine and eleven use explicit weights for the functional.
Orders thirteen and above use a cyclotomic embedding extended by
rational linearity. The exact overlap thresholds at eight, ten and
twelve supply the other cases of the bound.
[Height proof](proofs/supercritical-height.md) ·
[Small-order certificates](proofs/supercritical-height-small.md)

For admissible equal orders the universal threshold on the closed union is

| Order $n$ | $T_n$ |
|---|---|
| $5$ | $2\sqrt{4-\sqrt5}$ |
| $7$ | $\sqrt{\sec^2(\pi/7)+16\sin^2(\pi/7)}$ |
| $n\ge8$ | $2$ |

At every positive radius, existence of a dense orbit and density
of every orbit are each equivalent to $r\ge T_n$ on each of the three
seed domains. The closed action and the target closed union are the
same for each domain. Thus both density infima and $T_n$ are algebraic.
At $n\ge8$ the strict action at two gives dense orbits from every
noncentral open-union seed, with singleton strict orbits at
both centres and at every point outside the open union.
[Lean classification](../TDCSG/Supercritical/Height.lean) ·
[Independent review](proofs/referee-report-supercritical-height.md)

## The order-ten density endpoints

Let $G=2\mathbb Z[\eta]$ and $\eta=e^{i\pi/5}$. For $r\ge U_{10}$,
every seed in the active core has orbit closure equal to the whole
active core. At $U_{10}$ this includes all overlap seeds and their
single-center rotations, even at a rim contact. For $U_{10}\le r<2$ the
disk centers are fixed. At $r=2$ the active core becomes the entire
closed union. Thus both density predicates begin at radius two in all
three seed domains. [Order-ten closure theorem](../TDCSG/Supercritical/GoldenOrbit.lean)
· [Transfer between seed domains](../TDCSG/Supercritical/Domains.lean)

Use the scaled offset $\varphi(z-c)$ about either center $c=\pm1$.
A step of length $2\varphi$ in a decagonal direction rotates into the
overlap, exchanges centers, and undoes the rotation. The two endpoint
tests suffice for every closed disk test along this move. At the
scaled radius $\varphi U_{10}=2\sqrt{4-\sqrt5}$, a short edge of length
two between active offsets can be crossed by long steps. Golden
deflation produces legal walks at arbitrarily small scales. A
five-edge loop makes both center representations available within a
single orbit. [Bridge](proofs/supercritical-golden-bridge.md)
· [Deflation](proofs/supercritical-golden-deflation.md)
· [Orbit density](proofs/supercritical-golden-orbit.md)

The graph component of an active offset $x$ is the active part of
$x+G$. A finite three-decagon trap shows that the uniform short-edge
replacement fails at every closed radius from $5/2$ up to the
critical scaled radius, with that radius excluded. It also fails when
all ball tests are strict at the critical scaled radius.
[Exact components](proofs/supercritical-golden-exact.md)
· [Sharpness](proofs/supercritical-golden-sharp.md)

In physical coordinates, an active seed $p$ reaches exactly the active
points in the union of the cosets $1+\eta^j(p-1)+G$, for $0\le j<10$.
More precisely, a frame $z\mapsto uz+b$ is reachable at $p$ if its image
$up+b$ is active, $u$ is a power of $\eta$, and $b+u-1$ belongs to $G$.
The full frame transfers down to any $r\ge U_{10}$ where both endpoints
are active, even when this requires a different word.
[Exact affine frames](proofs/supercritical-golden-frame.md)
· [Independent review](proofs/referee-report-supercritical-golden.md)

The frame criterion also gives attainment of the least word cost at
any finite cost at least $U_{10}$. When either endpoint has finite
orbit, a gap in the possible next disk tests already gives attainment.
Since every orbit is finite below $F_{10}$, any missed finite infimum
at order ten must lie in $[F_{10},U_{10})$.
[Attainment theorem](../TDCSG/Continuation/AttainmentTen.lean)

## Large orders separate the overlap from the union

Let $k=\min(m,n)$ and let $U$ be the infimum of positive radii at which
every seed in the closed overlap has infinite orbit. If $k\ge110$, the
closed union has every orbit infinite exactly for $r\ge2$, so $T=2$.
At every positive radius and in each of the three seed domains, having
one dense orbit and having every orbit dense are both equivalent to
$r\ge2$. Density concerns the full closed union in all three cases.
[Exact radius-two endpoint](../TDCSG/Supercritical/LargeOverlap.lean)

For the same orders every overlap seed has infinite orbit whenever
$r\ge1+110/k$, including equality. Thus

$$
1<F\le U\le 1+\frac{110}{k}\le 2=T.
$$

For $k\ge111$ the last inequality is strict. For example, at
$(m,n)=(220,221)$ and $r=3/2$ every overlap seed has infinite orbit,
each disk center is fixed, and no orbit is dense in the full union.
For any fixed $r>1$, every overlap seed has infinite orbit once both
orders are sufficiently large. Both $F$ and $U$ tend to one as the two
orders independently tend to infinity. The bound $1+110/k$ is
sufficient.
[Threshold and limits](../TDCSG/Supercritical/LargeOverlap.lean) ·
[Overlap proof guide](proofs/supercritical-large-overlap.md)

**Local density.** For $m,n\ge7$, the orbit closure of any seed in the
open ball $|z|+1+100/k<r$ contains that ball. The two orders of applying
the left and right turn give endpoints differing by
$w=2(1-u)(1-v)$, where $u=\exp(-2\pi i/m)$ and
$v=\exp(-2\pi i/n)$. Two paths from a common input, reversing the
first path before following the second, realize the translation.
Following both paths by up to three left turns also gives translations
by $u^jw$ for $0\le j\le3$. These steps and their negatives implement
addition of $2\cos(2\pi/m)-1$ modulo one along two independent segment
directions. The increment is irrational. The short segments fill a
neighborhood of each point in the orbit closure inside the ball.
Connectedness gives the whole ball.
[Local density proof guide](proofs/supercritical-large-local.md)

**Reaching the ball and reversing the path.** For $1+7/k\le r\le2$,
take an overlap seed and a center at distance $a\ge1$ from it. The
circle of radius $a$ about that center meets the unit circle about
the other center. A nearest power approaches an intersection point
within $a\pi/k$. Another nearest power about the other center reaches
distance at most $3\pi/k<10/k$ from zero. This fits the local density
margin even at $r=1+110/k$.

At $r=2$ every orbit from the closed union reaches the overlap, so it
reaches the central ball. To approximate a target in the open union
other than a center, first turn it into the open overlap. The approach
to the central ball then works at some radius strictly below two.
Consequently the path from the target reverses on the radius-two orbit
closure. The open union minus the centers is dense in the closed union,
so closedness supplies the remaining targets. Larger radii follow from
monotonicity on the union.
[Independent review](proofs/referee-report-supercritical-large.md)

## The overlap threshold is attained and persists

For every admissible pair, each seed in the closed overlap has infinite
orbit exactly when $r\ge U$. This includes seeds on either rim and seeds
that enter the overlap as the radius grows. The union threshold is
$T=\max(2,U)$. In particular $U=T$ if either order is at most six.
[Threshold and comparison theorems](../TDCSG/Supercritical/OverlapMono.lean)

The main step is persistence below radius two. Suppose every seed has
infinite orbit in the overlap at $1<s<2$. The point between the centers
at distance $s$ from the left center gives a necessary angular bound.
If $s\cos(2\pi/m)<1$, the two single-turn cycles through that point can
switch disks only at the original point. Their union then gives a finite
orbit. Reversing left and right gives the same condition for order $n$.
This also gives $U\ge\sec(2\pi/k)$ for $k\ge7$.
[Axial obstruction](../TDCSG/Supercritical/OverlapAxial.lean) ·
[Overlap proof guide](proofs/supercritical-overlap-mono.md)

The angular bound guarantees that a nearest rotation power can take a
point on the old rim into the old overlap. Its angular error is at most
half a step. At radius $r\ge s$, a seed close to
the left center can be moved at most $r-s$ into the old overlap by
projecting toward the right center. For the remaining seeds, project
onto the old left rim and rotate the projected point into the old
overlap. Applying the same rotation to the original seed is legal at
$r$ and preserves their distance, which is at most $r-s$. Every orbit
path from the point in the old overlap can then be replayed from the
nearby point at radius $r$. The offset has only finitely many possible
orientations, because each path's linear part is a root of unity of
order dividing $\operatorname{lcm}(m,n)$. A finite new orbit would
therefore give only finitely many possible old endpoints. When the old
radius is at least two, persistence follows from the union theorem.
[Geometric reduction](../TDCSG/Supercritical/OverlapMono.lean) ·
[Replay with the full radius margin](../TDCSG/Supercritical/OverlapReplay.lean)

## The thresholds approach tangency at an inverse-square rate

For $k\ge110$ the bounds are uniform in the two orders.

$$
1+\frac{2}{k^2}\le \sec(\pi/k)<F\le U
\le \sqrt{1+\frac{40000}{k^2}}\le 1+\frac{20000}{k^2},
\qquad U\ge\sec(2\pi/k).
$$

Thus both $F-1$ and $U-1$ have order $k^{-2}$ even if one order grows much
faster than the other. At or below $\sec(\pi/k)$, a nonidentity power of
the turn of order $k$ can return to the overlap only at a lens corner.
Every orbit that meets the overlap is then contained in finitely many
rotation cycles, including at equality. Attainment of $F$ makes the
lower bound on it strict.
[Explicit estimates and asymptotics](../TDCSG/Supercritical/QuadraticBounds.lean) ·
[Closed-lens proof](proofs/supercritical-quadratic.md#why-the-lower-endpoint-is-strict)

For the upper bound write $H=r^2-1$. At $1<r\le2$ with
$H\ge40000/k^2$, two turns take each overlap seed into the closed rectangle

$$
Q=\{z:|\operatorname{Re}z|\le H/8,\quad
       |\operatorname{Im}z|\le\sqrt H/8\}.
$$

The squared distances to the two centers sum to $2(|z|^2+1)$. This
identity keeps the first turn's error in the squared distance to the
opposite center of order $H$, making the second turn legal. Within a
neighborhood of $Q$, a turn changes the real coordinate by at most a
constant times $H$ and the norm by at most a constant times $\sqrt H$.
These estimates
keep the paths implementing the four translations inside both disks.
Every seed in $Q$ approximates all of $Q$, including the corners. At
$(m,n)=(200,201)$ and $r=\sqrt 2$, the quadratic bound holds with equality
and every closed-overlap seed has infinite orbit.
[Two-turn entry](proofs/supercritical-quadratic.md#reaching-the-thin-rectangle) ·
[Local density](proofs/supercritical-quadratic-local.md)

## Exact overlap threshold at large equal orders

For equal orders $n$, let $F_n$ and $U_n$ be the first and overlap radii.
They satisfy $F_n+3/n^2<U_n$ for $n\ge110$. For $n\ge111$ the strict
ordering is $1<F_n<U_n<2=T_n$. At $n\ge629$, the overlap radius is
algebraic and equals the polygon contact radius

$$
N_n=\sqrt{\sec^2(\pi/n)+16\sin^2(\pi/n)}.
$$

Every seed in the closed overlap has infinite orbit exactly for $r\ge N_n$,
including at contact. The cutoff 629 suffices for the proof.
[Finite-order gap](proofs/supercritical-equal-gap.md) ·
[Exact threshold](proofs/supercritical-sharp-overlap.md)

Below $N_n$, the two polygons through the lens corners give a finite
orbit through a point of the overlap whenever $r>\sec(\pi/n)$. Attainment
of $U_n$ and the lower bound $F_n>\sec(\pi/n)$ give $U_n\ge N_n$.
For the reverse inequality, suppose a finite orbit meets the overlap
at $N_n$. Include the orbits of its reflected seeds and choose an overlap
point of least norm with nonnegative coordinates. One turn bounds its
imaginary coordinate by $\tan(\pi/n)$, and a pair of turns bounds its
real coordinate. Following two pairs in one order and reversing them
in the other gives an exact vertical step. The common endpoint satisfies
the disk test with equality at the upper lens corner. Minimality forces the
chosen point within $3b^2/4$ of zero, where $b=2\sin(\pi/n)$.
[Descent at contact](proofs/supercritical-sharp-overlap-geometry.md)

With $u=\exp(-2\pi i/n)$, the four-block construction gives an infinite
orbit starting at zero for $r_0=|2-u|+272|1-u|^4$. For $b\le1/100$,
the contact radius is at least $r_0+3b^2/4$. Transport from zero to the
minimum makes its orbit infinite, contradicting finiteness at contact.
Persistence gives all larger radii.
[Infinite orbit from zero](../TDCSG/CriticalRadius/UniformUpperBound.lean) ·
[Exact overlap theorem](../TDCSG/Supercritical/SharpOverlap.lean)

The branching bound and four-block margin give
$n^2(F_n-1)\to4\pi^2$. Substitution of the exact overlap radius gives

$$
n^2(U_n-1)\to\frac{17\pi^2}{2},\qquad
n^2(U_n-F_n)\to\frac{9\pi^2}{2},\qquad
\frac{U_n-1}{F_n-1}\to\frac{17}{8}.
$$

[Equal-order limits](../TDCSG/Supercritical/SharpOverlapLimits.lean) ·
[Independent review](proofs/referee-report-supercritical-equal.md)

## The common closure of the infinite orbits

The **active core** is the union of the rotated copies of the closed
overlap obtained by taking powers about either center separately. It is
compact and invariant. A seed belongs to it exactly when its orbit meets
the overlap. Outside the core a seed in a disk traces its single rotation
cycle, and a seed outside both disks is fixed. For an admissible pair at
$r\ge U$, membership in the active core is equivalent to infinitude.
[Active core and its orbit formulas](../TDCSG/Supercritical/ActiveCore.lean) ·
[Infinitude on the core](../TDCSG/Supercritical/ActiveCoreDensity.lean)

When $k\ge110$ and

$$
r\ge\min\left(1+\frac{110}{k},\sqrt{1+\frac{40000}{k^2}}\right),
$$

every orbit from the active core has closure equal to the whole core.
The proof uses the central ball or rectangle as a common reachable
region. A dense set of overlap targets avoids all rim contacts along
its orbit, so those targets can reach the region at a slightly smaller
radius. Their paths reverse on the orbit closure. Continuity of the
full-plane rotations then recovers all the rotated copies of the
closed overlap. From radius two the active core is the entire closed
union. Both sufficient bounds include equality.
[Active core proof guide](proofs/supercritical-active-core.md) ·
[Independent review](proofs/referee-report-supercritical-scale.md)

![The mixed-order active core at radius three halves, a finite cycle, and the schematic ordering of the equal-order thresholds](figures/radii/03-active-core.svg)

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

## What changes when the two return words are prescribed?

Code an irrational rotation of slope $0<a<1$ by recording whether
each step wraps past one. Let the two return words act globally as
translations by $ah$ and $(a-1)h$, with $h\ne0$. To perform this
sequence in the disks, every intermediate letter of each word
must be legal. Minimize the radius over placements of the segment.
The [placement theorem](proofs/critical-sturmian-placement.md) gives an
algebraic minimum. The [strictness theorem](proofs/critical-sturmian-strict.md)
limits contact with the rim to at most two consecutive returns.

That bound is [sharp even at the minimum](proofs/critical-sturmian-two-rims.md).
Take the phase $1-a$. Append an excursion and its exact reversal to
the wrapping word and prepend the same loop to the other word.
The first two returns use the loop from the same site. Extending the
excursion can raise the optimal radius above any prescribed bound
while preserving both translations and both signed turn totals.
The construction works at positive mixed orders whenever the two
translations have such spellings. It counts returns that require
the rim, allowing multiple contacts inside a return.

A different phase realizes a strict infinite orbit at the same
radius. Even keeping the seed of the two-contact track, the
[fivefold example](../scripts/critical-radius/PlacementSeed.lean) has an infinite
orbit at a smaller radius where the prescribed pair cannot run
at any phase.

### When does optimization over spellings attain its infimum?

Fix an irrational slope $0<a<1$ and let $l=\operatorname{lcm}(m,n)\ge3$.
After each signed block, record the affine map so far. Its **offset**
is the image of zero. Include the identity before the first block.
We allow a word to be replaced by another with the same affine map
and signed totals, using a subset of the old intermediate maps and
legal wherever the original was legal at every radius. Consider any
feasible family of word pairs closed under these replacements. One
may fix both translations and both signed totals.

The [minimum criterion](../TDCSG/CriticalRadius/SpellingReductionMinimum.lean)
is exact. There is a least feasible radius if and only if arbitrarily
close competitors can be chosen with a **single bound on every conjugate
of every intermediate offset**. Conjugates are the images under all
complex embeddings of the cyclotomic field of order $l$. The bound
is required for both words, including the parts between returns. An
attained minimum is algebraic. Its square and a minimizing base point
lie in that field, and the same pair and base work for every phase.

The proof [removes repeated frames](../TDCSG/CriticalRadius/SpellingReduction.lean).
Erasing a loop can change a literal signed total. Each nonzero
translation visits both disks, so one can put back whole turns at
surviving blocks. To allow this correction, track the turn residues
alongside the affine map. For $m,n>1$ every unrestricted affine
motion has exactly
$$
D=\frac{\gcd(m,n)}{\Phi_l(1)}
$$
possible left-turn residues. Here $\Phi_l$ is the $l$th cyclotomic
polynomial. Its value at one is $p$ for $l$ a power of a prime $p$
and one otherwise. The [residue theorem](../TDCSG/CriticalRadius/SpellingReductionKernel.lean)
gives a bound of **strictly fewer than $LD$ blocks** when there are
$L$ distinct intermediate maps. Equal prime orders, including seven,
give $D=1$. Orders seven and fourteen give $D=7$. The residue count
is exact for unrestricted words. Some of those words may cost more
than a prescribed radius.

### Two return words at the first radius in degree four

Let $m,n\ge3$ with $l=\mathrm{lcm}(m,n)\in\{5,8,10,12\}$.
For each irrational $0<a<1$ in the rotation field, the infimum
over **all** pairs of return words is [exactly the first
infinite-orbit radius](proofs/critical-quartic-tracks.md).
This includes seven unordered mixed pairs. At equal orders the
infimum is algebraic, even with one pair required to work at
every phase. The proof leaves open whether it is a minimum
for each slope. The criterion above now tests attainment at
the first radius itself.

Here is the stronger statement about a particular seed. Suppose
$p$ has infinite orbit at $r$. For any $s>r$ there are two words
and a nonzero displacement $d$ such that the sites
$$
p+\{x+ja\}d,\qquad j=0,1,\ldots
$$
follow the selected returns for every phase $x$. Braces denote
fractional part. Both words are legal at every site. One translates
by $ad$, the other by $(a-1)d$. The choice records whether the
fractional part wraps past one. This says nothing about intervening
visits during a word.

Compare two legal paths from $p$ with the same linear part and
nearby endpoints. Reversing one after the other gives a small
translation with a little extra room for its tests. In degree four
the rational span of the short shifts contains $v,av,a^2v$ for
some nonzero $v$. After clearing denominators, choose integers
$i,j$ with $d=(i+ja)v$ arbitrarily small. Now $d,ad$ both lie
in the integer span. [Rounding the coefficients](../TDCSG/CriticalRadius/QuarticTracksRound.lean)
along straight segments keeps every partial sum near the starting
point, even when $i,j$ are large.

### What could fail at orders seven, nine, fourteen and eighteen?

At these orders the rotation field $K$ has degree six and its real
part $F$ has degree three. Fix an irrational $a\in F$ and a set $S$
of cyclotomic integers. There is a [sharp test](proofs/critical-cubic-rank.md)
for arbitrarily small nonzero shifts $h$ with both $h$ and $ah$
in the integer span of $S$. The rational span of $S$ must contain
$xF$ for some $x\ne0$, and that condition suffices. A single slope
thus tests every irrational slope in $F$.

A [four-word itinerary](proofs/cubic-itinerary.md) on one segment
uses both $a$ and $a^2$ modulo one. With $a^2$ chosen on the square
steps, even arbitrary infinite subsequences of marked positions
retain displacement rank three over $\mathbb Q$. For $\varphi(n)=6$,
if one eligible slope has arbitrarily small two-word placements
arbitrarily close above onset, one fixed infinite critical seed
supports these four-word itineraries for **every** eligible slope
at every strict enlargement and arbitrarily small positive scales.
The converse also holds. This leaves attainment of such an itinerary
at the critical radius open.

Apply the test to differences of reachable frames with equal
linear part. Suppose the first radius is nonalgebraic. At every
infinite critical seed, at every positive cutoff, the rational
span already contains a nonzero pair $h,ah$. If the all-phase
placement infimum differs from the first radius even for one
irrational field slope in $(0,1)$, the
[critical orbit theorem](../TDCSG/CriticalRadius/CubicRankCritical.lean)
forces the following behavior at **every** infinite critical seed.
For all sufficiently small cutoffs the span has rational dimension
four and contains no $xF$ with $x\ne0$. For each fixed irrational
slope the nonzero pairs in the integer span then have a positive
lower bound on $|h|$, uniform over these cutoffs.

Even [a dense integer span](../TDCSG/CriticalRadius/CubicRankExample.lean)
can have exactly this obstruction. The example specifies generators
algebraically. Can reachable disk motions produce such a span and
preserve it at all smaller scales? The [four-order tests](../scripts/critical-radius/CubicRank.lean)
leave this question open.

[Return scales and loop rotations](proofs/critical-sturmian-scale.md)
give two ways to probe this obstruction. Fix any positive lower bound
on displacement length. Sufficiently close above the first radius,
every placement respecting this bound already works at the first
radius with the same translations, possibly at a different base.
Even one such placement proves algebraicity. At the four orders above,
if one irrational field slope in $(0,1)$ has the first radius as
its infimum and misses it, then every such slope has that infimum.

Conversely, if any eligible slope fails to have that infimum, there is
one jump tolerance for which every loop of infinite seeds has rotation
factor $u$ satisfying $u^6=1$. This holds throughout a right neighbourhood
of the first radius, including the endpoint, without assuming
nonalgebraicity. At seven this forces $u=1$. Under nonalgebraicity,
[finite prefix tests](../scripts/critical-radius/SturmianScale.lean) permit the slope
to vary with the prefix, even at a prescribed phase. Detecting a
fixed slope from those finite tests remains open.

### A test using the centres of two rotations

Take two words whose unrestricted affine maps rotate about distinct
centres $p,q$ with the same factor $u$, where $u^{12}\ne1$.
Pay the greater of the two prefix costs evaluated at their respective
centres, then add $11|p-q|$. At this price, either centre supports all
eligible irrational slopes, with arbitrarily small nonzero displacement
and one word pair per slope and displacement bound, valid across
phases. See [the construction](../TDCSG/CriticalRadius/RotationCentresPairs.lean).
The result applies at the four orders above.

For any nonzero order and a fixed such factor, these algebraic
prices have [the same lower bounds](../TDCSG/CriticalRadius/RotationCentresPrices.lean)
as the radii admitting infinitely many legal rotation centres
with that factor. Every price admits a strictly cheaper one.
The first radius is the infimum for that factor exactly when some
critical seed has [return chains](../TDCSG/CriticalRadius/RotationCentres.lean)
of that factor with arbitrarily small jumps. This criterion leaves
open the existence of such a seed at seven.

## Open questions

1. For the remaining admissible unequal orders, does one orbit become
   dense at $T$ itself? Does every orbit? The endpoint is settled at all
   admissible equal orders, at every pair with $U<2$ and at every pair
   with $\min(m,n)\ge110$. The general proof gives density above $T$.
2. What are the exact values of $U$ for the remaining pairs? The polygon
   formula gives $U$ at orders seven and eight and at equal orders
   $n\ge629$. At ten and twelve the exact values come from the first
   new three-polygon contact.
   For $k\ge111$ we have $U<2$, and if either order is at most six then
   $U=T\ge2$. Which remaining unequal orders have $U<2$?
   The exact values of $U_9$ and $U_{11}$ remain open.
3. What are the leading inverse-square constants for $F-1$ and $U-1$
   at mixed orders, and how do they depend on the ratio of the orders?
4. What is the exact first radius $F_7$, and is it algebraic?
5. Does every infinite orbit have closure equal to the active core at
   $U$ itself and throughout the range from $U$ to the sufficient density
   bound? Order ten has core density for every $r\ge U_{10}$. At
   eight and twelve core density holds for $U<r\le2$, and density
   extends to every larger radius. At the remaining radii, the first
   further contact of the rotation
   polygons gives a candidate radius to test by looking for paths to a
   region of known density.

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
The [large-order referee report](proofs/referee-report-supercritical-large.md)
records verification through `import TDCSG`, including radius two and
the endpoint of the sufficient overlap range.
The [scale and overlap referee report](proofs/referee-report-supercritical-scale.md)
records the integrated downstream checks and independent kernel replay for the
inverse-square bounds, active core and exact overlap criterion.
The [equal-order referee report](proofs/referee-report-supercritical-equal.md)
records the public checks and kernel replay for the polygon contact endpoint,
its algebraicity and the equal-order limits.
The [order-seven referee report](proofs/referee-report-supercritical-seven.md)
records integration, vertex certificates, downstream examples and kernel
replay for the closed and strict classifications.
The [frontier and polygon trap referee report](proofs/referee-report-supercritical-frontier.md)
records the public checks and exact engine runs for the polygon traps
and the earlier order-seven certificate. The
[small-order referee report](proofs/referee-report-supercritical-small-orders.md)
covers the stronger order-seven frontier and the exact endpoints at
eight and twelve.
The [order-ten referee report](proofs/referee-report-supercritical-ten-cover.md)
covers the exact overlap endpoint at ten and algebraicity at eight, ten
and twelve. The [golden referee report](proofs/referee-report-supercritical-golden.md)
checks the decagonal bridge, its sharpness, exact frames and both
order-ten density endpoints.
The [height referee report](proofs/referee-report-supercritical-height.md)
records the public endpoint checks and kernel replay for all admissible
equal orders.
The [plate review](proofs/referee-report-walls-phase.md#radius-plate-checks)
records the byte-identical reproduction and independent checks of all
three radius figures.
The checks concern the local Lean library.
The published blueprint and the comparator challenge track their own revisions
and statements.
