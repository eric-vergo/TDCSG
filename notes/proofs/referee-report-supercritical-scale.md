# Referee report on the inverse-square bounds, active core and overlap threshold

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Reviewed the changes from `7bd4415` through `fd27df2`. Let $k=\min(m,n)$,
$F$ be the first radius with an infinite orbit and $U,T$ the universal
infinitude thresholds on the closed overlap and closed union, respectively.
Both $F-1$ and $U-1$ have order $k^{-2}$ as the two orders tend independently
to infinity. For each admissible pair the overlap condition holds exactly
on $[U,\infty)$ and $T=\max(2,U)$. At the sufficient large-order bounds,
every infinite orbit has the same closure, the compact active core.
[Article](../supercritical-radii.md) ·
[Inverse-square proof guide](supercritical-quadratic.md) ·
[Overlap proof guide](supercritical-overlap-mono.md) ·
[Active core proof guide](supercritical-active-core.md)

## Bounds and endpoints

1. A nonidentity power of an order-$k$ turn has multiplier $u$ with
   $|1+u|\le2\cos(\pi/k)$. If a closed-overlap seed returns to the overlap,
   the upper bounds on its two squared distances to the opposite center
   force equality on both disks at both points whenever $r\le\sec(\pi/k)$
   and $k\ge5$. The sign in the estimate uses $r\le2\cos(\pi/k)$, which follows
   from $\cos(\pi/k)\ge3/4$. The proof covers equality by retaining both lens
   corners in the finite union of rotation cycles. The finite cover is
   invariant under the permutations because forward maps of a finite set
   into itself are also onto. An infinite orbit anywhere would have to meet
   the overlap. Thus the secant is itself a radius of finiteness, and
   attainment of $F$ makes the lower bound $\sec(\pi/k)<F$ strict. The old
   open-lens theorem is a corollary with its original hypotheses and conclusion.
   [Closed-lens returns](../../TDCSG/CriticalRadius/RadiusLens.lean) ·
   [Finite cover](../../TDCSG/Supercritical/QuadraticLower.lean) ·
   [Open-lens corollary](../../TDCSG/Continuation/RadiusLens.lean)
2. Write $H=r^2-1$ and $s=\sqrt H$. For $1<r\le2$ and $H\ge40000/k^2$,
   each half-step is at most $s/60$. The first power moves within $s/30$
   of the unit circle of the opposite center. The comparison along a fixed
   radius for the first center bounds the error in the other squared
   distance by $H/9$. This ensures the second power is legal at radius $r$.
   Its target has squared norm at most $H/64$, and its real coordinate has
   magnitude at most $H/8$. The closed rectangle has positive width and
   height, and both its sides remain included at equality.
   [Two-turn entry](../../TDCSG/Supercritical/QuadraticEntry.lean)
3. In that rectangle, $|z|\le s/4$. Within distance $s^2/200$ of a rectangle
   point the two budgets used in the proof reserve room for ten turns.
   Each turn changes the norm by at most $4s/125$ and the real coordinate
   by at most $19s^2/1000$. The bounds $29s/50$ and $8s^2/25$ on the norm
   and absolute real coordinate imply $|z|^2+2|\operatorname{Re}z|\le H$,
   so both disks contain each intermediate point. The same estimates
   apply in reverse. The difference of the two orders of the initial
   turns is a nonzero translation because neither turn factor is one.
   Reversing paths of length $2+j$ gives the two signs of each rotated
   difference, with $0\le j\le3$. Twice the step length is strictly below
   $s^2/200$. The four-step result uses an irrational return map and two
   nonparallel translation directions. The rectangle is connected, and
   every point of it in the closure is interior to the closure in the
   whole plane. This proves density on the closed rectangle and excludes
   finiteness.
   [Two-coordinate bounds](../../TDCSG/Supercritical/QuadraticLocal.lean) ·
   [Four-step criterion](../../TDCSG/Supercritical/LargeLocal.lean)
4. The upper bound $U\le\sqrt{1+40000/k^2}$ uses the rectangle below two
   and the radius-two density theorem at and above two. For $k\ge110$ the
   lower and upper estimates give
   $1+2/k^2<F\le U\le1+20000/k^2$. The two `IsTheta` statements use the
   componentwise order on $\mathbb N\times\mathbb N$, so the constants
   require no relation between the two growth rates.
   [Quadratic overlap bound](../../TDCSG/Supercritical/QuadraticOverlap.lean) ·
   [Asymptotics](../../TDCSG/Supercritical/QuadraticBounds.lean)

## Persistence on the growing closed overlap

1. For $1<s<2$, the axial seed at distance $s$ from the left center has
   a right cycle that meets the left disk only at the seed. Its left cycle
   also meets the right disk only at the seed if $s\cos(2\pi/m)<1$. Indeed,
   a nonidentity left power gives squared distance
   $s^2+4-4s\operatorname{Re}u>s^2$ by the bound on roots of unity. The two
   cycles then make a finite invariant set. Reflecting the construction
   gives the same obstruction for the right order. The proof uses the
   strict obstruction and makes no exclusion at equality.
   [Axial obstruction](../../TDCSG/Supercritical/OverlapAxial.lean)
2. Given $s\le r$ and a seed in the new overlap, if its distance to the
   left center is at most $s-(r-s)$, projecting to the old right disk keeps
   it in the old left disk and moves it at most $r-s$. In the other case,
   projecting to the old left rim moves it at most $r-s$ in either radial
   direction. The construction includes a seed at the center by choosing
   a radial direction there. The nearest rotation power takes the
   projection into the closed old overlap by the half-step cosine bound.
   Its application to the actual seed is legal at radius $r$ and preserves
   the distance to the rotated projection. These arguments permit zero
   enlargement and equality of the two distances with the margin.
   [Proximity lemma](../../TDCSG/Supercritical/OverlapMono.lean)
3. The refactored `LocalShifts` proof controls a closed ball of perturbations.
   At a letter active in the original orbit, triangle inequality places
   the corresponding perturbed point inside the enlarged closed disk.
   A letter inactive on the original path can be omitted. Finite generator
   periods allow this forward transport to cover the group orbit. The
   linear multiplier belongs to the finite set of $\operatorname{lcm}(m,n)$th
   roots of unity, which also covers mixed orders. If the new orbit were
   finite, the old orbit would be contained in the image of the product of
   two finite sets by the map subtracting the transported offset. This
   argument gives replay at equality and preserves the public small-shift
   conclusion on its original open neighborhood.
   [Closed-ball transport](../../TDCSG/Supercritical/LocalShifts.lean) ·
   [Infinitude replay](../../TDCSG/Supercritical/OverlapReplay.lean)
4. For an old radius at least two, the two domains agree for universal
   infinitude and the proof uses union monotonicity. Below two, the axial
   bound implies the half-step bound, so proximity and replay apply to
   every new overlap seed. The overlap condition requires a nonempty
   overlap and fails at all radii at most one, including tangency. The
   attained infimum therefore begins a full closed ray. At and above two,
   agreement with the union condition gives $T=\max(2,U)$. The axial bound
   prevents $U<2$ when $k\le6$. For $k\ge7$ the full-step secant is at most
   $U$, either directly by the axial bound at $U<2$ or because the secant
   is below two.
   [Overlap and union thresholds](../../TDCSG/Supercritical/OverlapMono.lean)

## Active core and full-plane closure

1. The active core is defined geometrically from rotations of the closed
   overlap. Finite periods and compactness give a compact set, including
   zero-order identity turns. Its invariance follows because changing
   which turn acts can only occur in the overlap. Reversing single-turn
   paths establishes the exact reachability criterion. Outside the core
   an orbit is a single rotation cycle or a fixed seed. At tangency an
   active seed can still have a finite orbit, while universal overlap
   infinitude makes activity equivalent to infinitude.
   [Active core geometry](../../TDCSG/Supercritical/ActiveCore.lean) ·
   [Core classification](../../TDCSG/Supercritical/ActiveCoreDensity.lean)
2. If an orbit contains a point whose closure covers a common reachable
   region, that region lies in the closure. A dense set of targets avoids
   the countable family of circles of radius $r$ with algebraic centers.
   Passing through the equal-order supergroup of order
   $\operatorname{lcm}(m,n)$ gives avoidance of actual rim contacts for the
   mixed-order target. Such a target can reach the region by a finite path
   valid at a strictly smaller radius, so the path reverses on the larger
   orbit closure. This gives the open overlap and then its closure. Legal
   smaller-radius paths on the open overlap and continuity of full-plane
   rotations recover each rotated copy. This avoids using continuity of
   a disk rotation at its rim. The central ball and the closed rectangle
   give the two sufficient ranges up to radius two. For orders at least three,
   the core equals the closed union at and above two. The large-order union
   density theorem applies there.
   [Common-region transfer](../../TDCSG/Supercritical/ActiveCoreDensity.lean) ·
   [Geometric review and examples](referee-report-supercritical-active.md)

## Public verification

The [supercritical umbrella](../../TDCSG/Supercritical.lean) and
[top-level library](../../TDCSG.lean) expose the reviewed modules through
`import TDCSG`. Lean 4.36.0 completed all 9,496 jobs in
`GIT_ALLOW_PROTOCOL=file caffeinate -i lake build TDCSG`. The reviewed modules
were lint-clean. The build replayed eight existing unused-tactic warnings
in `CriticalRadius/Eight` and twelve in `CriticalRadius/Twelve`.
The full engine and animation suite last ran at `7bd4415`.
[Baseline verification](referee-report-supercritical-large.md#public-verification)

Thirty-five fresh examples with only `import TDCSG` covered finiteness
exactly at the secant for both orientations of a mixed pair and for order
six, the strict first-radius comparison, closed-lens corner equality, the
open-lens corollary, and the quadratic entry and density endpoints.
The examples used the seed $i$ on both rims at $(201,200)$ and
$r=\sqrt2$, a corner of the local rectangle, and the mixed pair
$(150,10001)$ in the inverse-square inequalities. They also checked both
product-order asymptotics, the two sufficient active-core bounds at
separate equality examples, a finite active seed at tangency, the empty
core below tangency, and orbit closures at and above radius two.

The overlap tests checked a new rim seed $3/4$ at $(150,151)$ and $r=7/4$
using persistence from $s=5/3$, persistence up to and above two, the attained
threshold, the obstruction for empty and tangent overlaps, both formulas
relating $T$ and $U$, the full-step secant, and the angular bounds. The
transport and proximity tests include an offset exactly equal to the
radius increase, zero increase and the half-step secant at equality.

| Defining module | Theorems | Definitions |
| --- | ---: | ---: |
| Continuation.RadiusLens | 1 | 0 |
| CriticalRadius.RadiusLens | 3 | 0 |
| ActiveCore | 9 | 1 |
| ActiveCoreDensity | 5 | 0 |
| Domains | 18 | 0 |
| LargeLocal | 4 | 0 |
| LargeOverlapGeometry | 2 | 0 |
| LocalShifts | 3 | 0 |
| OverlapAxial | 1 | 0 |
| OverlapMono | 6 | 0 |
| OverlapReplay | 1 | 0 |
| QuadraticBounds | 3 | 0 |
| QuadraticEntry | 1 | 0 |
| QuadraticLocal | 2 | 0 |
| QuadraticLower | 4 | 0 |
| QuadraticOverlap | 4 | 0 |
| Total | 67 | 1 |

The inventory includes all public declarations defined in the sixteen
reviewed proof modules. The 68 roots each matched a `#print axioms` entry
and a declaration of the expected kind in the leanexport 3.1.0 stream.
The dependency closure contained 27,553 distinct theorem names, 8,207
definitions, 838 inductive types, 932 constructors and 840 recursors. Both
inventories reported only `propext`, `Classical.choice` and `Quot.sound`.
The empty default kernel accepted the stream through
`leanchecker --from-export`.

## Reproducing the replay

Use the [wall replay recipe](referee-report-walls-orbit.md#reproducing-the-replay)
and [declaration-kind decoder](referee-report-walls-star.md#reproducing-the-replay).
Remove the theorem-only filter and use this module selector.

```lean
  let selected (m : Name) := [
    `TDCSG.Continuation.RadiusLens, `TDCSG.CriticalRadius.RadiusLens,
    `TDCSG.Supercritical.ActiveCore, `TDCSG.Supercritical.ActiveCoreDensity,
    `TDCSG.Supercritical.Domains, `TDCSG.Supercritical.LargeLocal,
    `TDCSG.Supercritical.LargeOverlapGeometry, `TDCSG.Supercritical.LocalShifts,
    `TDCSG.Supercritical.OverlapAxial, `TDCSG.Supercritical.OverlapMono,
    `TDCSG.Supercritical.OverlapReplay, `TDCSG.Supercritical.QuadraticBounds,
    `TDCSG.Supercritical.QuadraticEntry, `TDCSG.Supercritical.QuadraticLocal,
    `TDCSG.Supercritical.QuadraticLower, `TDCSG.Supercritical.QuadraticOverlap].contains m
```
