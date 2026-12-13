# Referee report on Penrose walks and sharp radii

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Every generic and one-sided Penrose vertex set has covering radius
$1/\varphi$ for unit rhombs. Restricting either one-sided set to the
middle two levels raises the radius to one. With test centers scaled
by two, universal middle-level exposure and universal terminal exposure
along simple walks hold exactly for $0<r<2/\varphi$. Existence of
an exposed middle-level site holds exactly for $0<r<2$. A completed
finite exterior word with 17 switches has discontinuity arcs on
all 18 circles of the explicit walk throughout the strict range
$0<r<2/\varphi$.

## Mathematical checks

1. **Bounded walks and aperiodicity.** Along the segment joining two
   grid witnesses, nearby points cannot gain incident labels. At a
   single point, the incident labels form a finite coordinate cube
   connected by unit steps. Thus reachability of the incident
   labels is locally constant on the segment and extends to its end.
   Twice applying the estimate $|P(a)-5x/2|\le5$ gives the
   $B+10$ bound. A visit to level one or four is a two-edge
   excursion. The pentagon inequalities supply replacements in levels
   two and three using at most four edges and at most two additional
   units of radius. Separately, the lift
   $5a-\operatorname{weight}(a)\mathbf1$ has weight zero and
   uniformly bounded internal projection on each point set. Its
   differences prove uniform separation of the difference set.
   On an infinite arithmetic progression those differences would
   grow linearly in the internal projection unless the step
   vanished. [Bounded walks](walls-pentagrid-walk.md) ·
   [Detours](walls-deep-detour.md) · [Periods](walls-penrose-periods.md)
2. **All-vertex cover.** The thick triangle achieves the largest
   circumradius among the two unit rhombs. The squared-distance
   comparison against its circumcenter is affine in the vertex, so
   the three corner bounds imply coverage throughout the triangle.
   The same argument applies to the other triangle and the thin rhomb.
   For the lower bound the three nearest corners of a thick rhomb
   are exactly $\varphi-1$ away and the fourth is one unit away.
   If another vertex $p$ were closer, the point a quarter of the
   way from the circumcenter to $p$ would still lie in the rhomb.
   That point would be less than $3(\varphi-1)/4<1/2$ from $p$,
   contradicting separation from nonincident tiles. The separation
   proof uses the opposite edge heights and the connectedness of
   the open half-unit disk within the locally finite tiling.
   The ceiling lines of two adjacent grid directions yield a thick
   rhomb within a fixed radius, so the lower bound transfers to both
   one-sided limits. Similarity gives the radius $s/\varphi$ for edge
   length $s$. At edge length two the numerical cutoff lies below
   the critical radius of the fivefold interior TDCSG group, which
   is finite at this radius.
   [Upper bound](walls-rhomb-radius.md) · [Vertex star](walls-rhomb-star.md) ·
   [Sharp hole and scale](walls-rhomb-hole.md)
3. **Middle-level cover and exposure.** Both intermediate
   corners of each grid crossing belong to levels two and three.
   The triangle inequality gives a unit covering disk at one of these
   two corners throughout the rhomb. The hole at $P(3,1,-2,-2,1)$
   has five middle-level neighbors at unit distance. Parseval limits
   closer candidates to a single positive coordinate or two distinct
   positive coordinates. The first has distance one. An adjacent
   pair has distance $\varphi$, and a nonadjacent pair violates the
   internal window. At radii below two, the inward contact of each
   of the five neighbors is clear by the squared-distance identity.
   At equality the argument approaches a contact from outside its
   own disk and uses local finiteness to find a different closed
   disk covering the limit. This handles the equality endpoint of
   existential exposure. [Middle-level cover](walls-deep-cover.md)
4. **Threshold for simple walks.** The short-difference
   classification reduces horizontal clearance to unit steps across
   levels and the shorter adjacent roots within a level. The
   horizontal contact depends only on the level of the tested
   site, so simultaneous generic realization of each pair suffices
   for clearance against the entire one-sided point set. At
   $r=2/\varphi$ the maximal outward component along one of the
   five ring directions is always at least one, the exact condition
   for a preceding disk to cover the contact. All five sites occur
   earlier on the same simple walk. This gives a counterexample
   to universal exposure including equality.
   [Clearance](walls-clearance.md) · [Ordered ring](walls-deep-ring.md)
5. **Completed words.** Each coordinate step alternates disks,
   and a forward run of one to five turns produces its required
   pulled displacement. The preceding tests and pending test are
   therefore in the specified order. Below the threshold, the
   strict horizontal clearance also works against later disks.
   It keeps the suffix active at the unrestricted output of the
   target block. A noninitial interior block of length five would
   return the next test to the preceding center, contradicting
   simplicity. The final block has length one, and the initial
   block of the explicit ring is nontrivial by its first
   displacement. At contact the closed-disk convention makes the
   block idle. Its exterior-side limit rotates by a nontrivial
   angle, and injectivity of the physical suffix preserves the jump.
   The upper obstruction concerns a strictly active prefix reaching
   the final ordered contact. Other histories can test different
   pulled centers. [Program](walls-deep-program.md) ·
   [Persistent jumps](walls-deep-persistent.md)

## Exact plate comparison

I regenerated all seven SVGs with the pinned Lean toolchain and
compared them to the committed files. The diff was empty. I rendered
plate 7 with librsvg and inspected the walk order, site labels,
legend, radius-one contact and equality panel.
[Plate and generator](../figures/walls/README.md#7-the-sharp-contact-radius)

An independent calculation in $\mathbb Q(\varphi)$ rebuilt the ring
from its labels and used the five dot products to test all projected
pairs, both shifted windows at $\pm1/101$, and each contact inequality.
All 18 projections were distinct and all 17 steps had unit length.
The smallest difference of squared distances from the radius-one
contact to an earlier center and to the terminal center was
$4-2\varphi>0$. At $r=2/\varphi$ exactly two earlier circles
contained the illustrated horizontal contact on their boundaries.
The same calculation tested the five unit neighbors and the
two-coordinate candidates for the middle-level hole at both
endpoints of the shift interval $[-1/100,1/100]$. Each excluded
candidate violates the same supporting inequality throughout that
interval.

## Formal verification

The [public umbrella](../../TDCSG/Walls.lean) exposes all 20 modules.
`GIT_ALLOW_PROTOCOL=file caffeinate -i lake build TDCSG` passed
9,234 jobs with no wall warnings. Lean replayed 20 existing
unused-tactic warnings in `CriticalRadius/Eight.lean` and
`CriticalRadius/Twelve.lean`.

| Defining modules | Public theorem records |
| --- | ---: |
| `DeepClearance`, `DeepPentagon`, `DeepShort` | 11 |
| `DeepCover`, `DeepCoverContact`, `DeepCoverSharp` | 17 |
| `DeepDetour`, `PentagridDeepWalk`, `PentagridWalk`, `PentagridEdges` | 15 |
| `DeepProgram`, `DeepProgramRing`, `DeepPersistent` | 21 |
| `DeepRing`, `DeepSideThreshold`, `DeepThreshold` | 20 |
| `PenrosePeriods` | 7 |
| `RhombHole`, `RhombRadius`, `RhombStar` | 17 |
| Total | 108 |

I used Lean 4.36.0 and selected the modules in the table in the
[wall replay recipe](referee-report-walls-orbit.md#reproducing-the-replay).
The counts include generated public theorem records. All 108 roots
matched `#print axioms` and appeared in the `leanexport` data
among 23,304 distinct theorem names. Both checks gave only
`propext`, `Classical.choice` and `Quot.sound`.
`leanchecker --from-export` accepted the export from an empty
default kernel environment.
[Export decoder](referee-report-physics-kernel.md#reproducing-the-replay)

Eight fresh examples using only `import TDCSG` checked the
unit-scale covering equivalence, the generic hole, the doubled
covering equivalence, finiteness at the doubled cutoff, the
middle-level cover, both exposure equivalences, and the exact
threshold for a compiled terminal all-active jump. The orbit
and animation suite results from the previous round are in the
[tiling review](referee-report-walls-tiling.md).
