# Referee report on the order-ten overlap threshold and small-order algebraicity

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Reviewed `b8ae39f..4bbb998`. For centers at $-1,1$, the exact threshold
for universal infinitude on the closed overlap at order ten is
$R=\sqrt{34-14\sqrt5}$. Every overlap seed at $R$ has infinite orbit.
The union threshold is two, and $\varphi R=2\sqrt{4-\sqrt5}=T_5$ for
$\varphi=(1+\sqrt5)/2$. At orders eight, ten and twelve, the first and
universal overlap radii satisfy $F<U<2=T$. Both density infima equal two,
and all five thresholds in each order are algebraic over $\mathbb Q$.
[Radius article](../supercritical-radii.md) ·
[Tenfold cover](supercritical-ten-cover.md)

## Exact reconstruction

I used coordinates $x+i s y$, with $x,y\in\mathbb Q(\sqrt5)$,
$s=\sin(\pi/5)>0$ and $s^2=(5-\sqrt5)/8$. Each arithmetic operation
used rational coefficients of $1$ and $\sqrt5$. For opposite-sign
coefficients $a,b$, the sign of $a+b\sqrt5$ is the sign of $a$ times
that of $a^2-5b^2$. For same-sign coefficients use their common sign.
For a letter at center $c=\pm1$, use $z\mapsto c+(C+i\varepsilon s)(z-c)$,
where $C=(1+\sqrt5)/4$ and $\varepsilon=-1$ for lowercase and $+1$ for
uppercase. The squared disk distance at each step is
$(x-c)^2+s^2 y^2$. This recurrence uses the physical coordinates and
works independently of Lean's cyclotomic numerator representation.
[Generator and word definitions](../../TDCSG/CriticalRadius/Basic.lean)

The three polygons in either center chart have initial coordinates
$\sqrt5-1$, $3-\sqrt5$ and $(3-\sqrt5)(1+e^{i\pi/5})$. Iterating
$e^{i\pi/5}$ gives 30 distinct chart vertices. Testing the switch
$u\mapsto2-u$ at each vertex gives minimum omitted squared distance
$34-14\sqrt5$, at the third polygon's angles $\pm3\pi/10$. Below $R$,
every legal chart switch stays in the finite set. The axial point
$B=\sqrt5-2$ corresponds to the first polygon's initial vertex in the
left chart. Both of its disk distances are at most $\sqrt5-1$.
The lower-bound theorem applies this trap at a hypothetical smaller overlap
threshold and uses attainment to contradict finiteness of the axial orbit.
[Polygon trap](../../TDCSG/Supercritical/PolygonTrap.lean) ·
[Attained overlap threshold](../../TDCSG/Supercritical/OverlapMono.lean)

At $F_{10}=\sqrt{4-\varphi}$ the return chart is $tu$ with
$u=-C+is=e^{4\pi i/5}$ and $t\in[-\sqrt5,\sqrt5)$. I checked all 28
pre-letter disk tests at the two endpoints of each word's interval and
both affine endpoint values for each word. The words `bbAB`, `abAA` and
`aaaBBB` give translations by $2\varphi-2$ on the first two intervals
and by $2\varphi-2-2\sqrt5$ on the third. Their tests hold over the
closed intervals by convexity, so the half-open convention can assign
both ties at $1-\varphi$ and $1$ to the branch on the right. The phase
increment is $1/(\varphi+2)$, irrational by irrationality of $\varphi$.
Distinct phases in $[0,1)$ map to distinct planar points, yielding
infinitely many points of one orbit. For either target rectangle, the
longitudinal coordinate has magnitude at most $447/200<\sqrt5$.
Projection therefore lands on the interior of the original or reflected
chord. The perpendicular distance is at most $19/200$, and
$F_{10}+19/200<1.64<R$. Conjugation and radius transfer extend
infinitude to the two closed rectangles.
[Return words](../../TDCSG/Suspension/Itinerary.lean) ·
[Chord target theorem](../../TDCSG/Supercritical/TenCoverChord.lean)

For a hypothetical finite orbit meeting the overlap, take a minimum
of the norm among the overlap points of its negated and conjugated
orbits as well as the original orbit. The two symmetries allow that
minimum to lie in the first quadrant. Write its physical coordinates as
$(x,Y)$. The left disk gives $x\le R-1<7/10$. A counterclockwise
right turn preserves the right distance. If it decreased $x$, the
identities $|z+1|^2=|z-1|^2+4x$ and $|z|^2=|z-1|^2+2x-1$ would
keep the turned point in the overlap and strictly decrease the norm.
Thus $sY\le(1-C)(1-x)$, and $Y\le t_0(1-x)$ for
$t_0=s(5-\sqrt5)/5=\tan(\pi/10)$. The actual seed is in the overlap,
which supplies its first disk test regardless of the first letter.
[Sector reduction](../../TDCSG/Supercritical/OverlapSector.lean)

The coarse triangles are $ABE$, $BEF$, $BCD$ and $BDF$, cut at
$x=\sqrt5-2$ and along $BE$ and $BD$. The midpoint splits of $ABE$,
$BEF$ and $BDF$ produce thirteen triangles in total. I independently
formed the midpoint vertices from the physical coordinates in the proof
guide and matched them, the words and the target axes against the Lean
rows. [Certificate table](supercritical-ten-cover.md#certificate) Each
triangle has positive area. Their doubled physical areas sum to
$(7/10)(2-7/10)t_0$, the doubled area of the sector. The Lean sector and
midpoint lemmas establish coverage, including the shared edges.
[Triangle checks](../../TDCSG/Supercritical/TenCover.lean) ·
[Midpoint subdivision](../../TDCSG/Supercritical/Midpoints.lean)

All 39 vertex endpoints and 333 post-initial disk tests passed. The
eight rim ties were at $B$, at the following positions from the start
of the word. Midpoints below are written with subscripts.

| Sector triangle | Word | Rim positions at $B$ |
|---|---|---|
| $M_{AB}BM_{BE}$ | `abABBAABabABa` | 6, 7 |
| $BM_{BE}M_{BF}$ | `baabbaBAABa` | 4, 5 |
| $BCD$ | `abbaBAABBAbaabA` | 8, 9 |
| $BM_{BD}M_{BF}$ | `BabbaBAbaabbaBAABa` | 3, 4 |

The smallest positive squared disk slack is
$(19389\sqrt5-43345)/1000$. The maximum absolute longitudinal
coordinate is $1$, and the maximum squared transverse coordinate is
$(3625-1621\sqrt5)/40<(19/200)^2$. These extrema count the vertices
of all thirteen rows. Three first-letter tests would fail on the
interpolation vertices $C,D$ of $BCD$ and $D$ in the $D$ corner of
$BDF$. Each fixed affine prefix pulls the later closed disk test back to
a convex set. The two rectangle inequalities are convex as well. The
three vertex tests therefore apply to any overlap seed in the triangle
throughout its prescribed word, once its first turn is supplied by overlap
membership. The exact checker uses denominator 100 for midpoint numerators
and compares the squared disk test with $10^4R^2=480000-280000\varphi$.
In the target frame the two tests compare the norms of the sum and difference
of the rotated numerator and its conjugate against 447 and 19. These
norms are 200 times the absolute values of the physical coordinates.
[Arithmetic soundness](../../TDCSG/Supercritical/TenCoverArithmetic.lean)

## Threshold consequences

The endpoint theorem supplies zero as a point of the overlap, which is
required by the definition of `AllInfinite`. It excludes every finite
overlap orbit at $R$ by routing the hypothesized minimum to an infinite
one. Together with the trap and the attained threshold theorem this
establishes the whole closed ray $r\ge R$. In the admissible order range
$T=\max(2,U)$, so $T_{10}=2$. The scale identity follows from
$\varphi^2=(3+\sqrt5)/2$ and
$((3+\sqrt5)/2)(34-14\sqrt5)=4(4-\sqrt5)$, taking the nonnegative
square roots. An orbit-level interpretation of the scale identity would
need a map that respects the two centers and each intermediate disk test.
[Exact threshold and scale identity](../../TDCSG/Supercritical/TenCoverExact.lean)

The first radii are the attained `criticalRadius` values at the three
equal orders. For admissible orders the union and both density infima
coincide, and the maximum formula selects either the rational value two
or the overlap radius. This proves the transfer of rational algebraicity
from the overlap radius to the other three infima for any admissible
pair. The small-order theorem also uses the known first-radius radicals,
so it proves algebraicity of all five normalized thresholds. Universal
closed-union infinitude holds at two, and closed-union density holds
strictly above two. Density at two remains an endpoint question for all
three orders. For the order-ten active core at $U$, the axial strict
orbit provides a test case. The two first omitted switches are legal
at equality for closed turns and excluded by strict turns. Establishing
the closed orbit's density there would require control of return paths
at those contacts as well as at seeds that reach the rectangles with
strict margin.
[Algebraicity](../../TDCSG/Supercritical/SmallOrderAlgebraicity.lean) ·
[Density infima](../../TDCSG/Supercritical/Equality.lean)

## Public verification

The [public umbrella](../../TDCSG/Supercritical.lean) exports all five
modules through `import TDCSG`. With Lean 4.36.0,
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=3 lake build TDCSG`
passed all 9,576 jobs. The build retains 20 existing unused-tactic
diagnostics from `CriticalRadius/Eight` and `CriticalRadius/Twelve`.
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=3 lake test`
passed all 4,654 orbit-engine checks. PILean checked 16 animations
with zero engine errors and zero label gaps below three pixels.

Twenty-six downstream examples importing only `TDCSG` passed. They
exercise the exact radicals, the necklace inequality, infinitude of
every order-ten overlap seed at equality, failure below that equality
including radius zero, first infinitude on the overlap, both open- and
closed-union infinitude at two, and closed-union density above two. They
also check the golden-ratio formula, all five order-ten infima, threshold
separation and algebraicity at the three small orders, and algebraicity
transfer at arbitrary admissible orders. A final example checks that a
common-syndrome ball still exists in the open union at $U_{10}<T_{10}$.
[Syndrome ball theorem](../../TDCSG/Walls/SyndromeBall.lean)

| Defining module | Theorems | Definitions | Inductive types | Constructors | Recursors |
|---|---:|---:|---:|---:|---:|
| `SmallOrderAlgebraicity` | 6 | 0 | 0 | 0 | 0 |
| `TenCover` | 3 | 0 | 0 | 0 | 0 |
| `TenCoverArithmetic` | 14 | 9 | 0 | 0 | 0 |
| `TenCoverChord` | 5 | 2 | 0 | 0 | 0 |
| `TenCoverExact` | 4 | 0 | 0 | 0 | 0 |
| Total | 32 | 11 | 0 | 0 | 0 |

The inventory includes the equation theorems and two generated matcher
definitions exported by the arithmetic module. All 43 roots matched
`#print axioms` entries and declaration kinds in the leanexport 3.1.0
stream. Its dependency closure contains 22,996 theorem names, 7,454
definitions, 767 inductive types, 857 constructors and 769 recursors.
The export is 194,121,509 bytes. The axiom inventories in both checks
contained only `propext`, `Classical.choice` and `Quot.sound`.
`leanchecker --from-export` accepted the stream in the empty default kernel.

## Reproducing the replay

Use the [wall replay procedure](referee-report-walls-orbit.md#reproducing-the-replay)
and the [declaration-kind decoder](referee-report-walls-star.md#reproducing-the-replay).
Remove the theorem-only filter and select these defining modules.

```lean
  let selected (m : Name) := [
    `TDCSG.Supercritical.SmallOrderAlgebraicity, `TDCSG.Supercritical.TenCover,
    `TDCSG.Supercritical.TenCoverArithmetic, `TDCSG.Supercritical.TenCoverChord,
    `TDCSG.Supercritical.TenCoverExact].contains m
```
