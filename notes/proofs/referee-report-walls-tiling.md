# Referee report on rhombs recovered from four wall observations

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The four-corner rule gives a locally finite face-to-face tiling of
the plane for each one-sided Penrose limit at observer $9$. For every
fixed disk, four sufficiently late observations at unit scale
determine exactly the tiles meeting the disk, including tiles
crossing its boundary. The starting stage selects the parity. The
threshold works for all positive physical radii. This review covers
the ten geometry modules following the
[observer and Penrose review](referee-report-walls-penrose.md).

## Mathematical checks

1. **Windows and cells.** The four windows are projections of
   the slices of $[0,1]^5$ at levels $1,2,3,4$. At level one the
   slice coordinates are convex weights on the five roots. At level two the
   component in one root direction is at most $1+\tau/2$,
   since the matching coordinate is at most one and all other
   components are at most $\tau/2$. Each vertex of the scaled pentagon
   is obtained by placing unit mass on two coordinates. Complementing
   all coordinates gives the other levels. For a generic shift an
   accepted internal point satisfies strict supporting inequalities.
   A slightly larger multiple has a closed-slice witness. Diluting
   that witness towards the slice barycenter puts every coordinate
   strictly between zero and one. Fourier inversion then gives
   the pentagrid point from the physical projection of the label
   minus its witness. The height offsets have internal projection
   $-u$ and sum zero, giving the required sign of the shifted window.
   [Cube slices](walls-penrose-slice.md) · [Pentagrid](walls-pentagrid.md)
2. **Crossings and coverage.** Three integral heights would force
   one doubled component of $u$ into $\mathbb Z[\varphi]$.
   Genericity excludes that, so exactly two coordinates can change
   at a crossing. Their four independent choices project to a
   rhomb with unit sides. Coverage also holds for dual cells of
   singular grids. The strip potential is the upper envelope of
   the integer-slope affine functions of one height, with equality
   precisely on the closed strip. The slopes at a grid point $x$
   are within $5$ of $5x/2$. Thus on the boundary of the disk of
   radius $5+|y|$ the potential minus the linear functional with
   slope $y$ decreases in the inward direction. An interior minimum
   has $y$ in the hull of its active slopes by strict separation.
   Choose a minimizer of greatest norm. If it has at most one
   integral height, a short move perpendicular to that direction
   leaves the potential difference constant and can increase the
   norm. The minimizer therefore occurs at a crossing.
   [Rhombs](walls-rhomb.md) · [Coverage](walls-potential.md)
3. **Four-corner converse and faces.** Cell weights lie between
   one and four. A positive unit edge changes the weight by one
   modulo five, hence by one exactly in this range. Fixed-weight
   injectivity then identifies the neighboring label as the old
   label plus the corresponding basis vector. In a candidate
   rhomb join the witnesses for the two pairs differing by one
   basis vector. The joining segments each hit its grid line.
   The segment between those two hits crosses the other line
   while all remaining heights stay strictly in their strips.
   Thus every detected rhomb is a crossing tile. The potential
   shows a projected label in a tile is one of the incident
   labels, and that intersecting cells share precisely the convex
   hull of their common labels. For distinct grid points, labels
   can differ in at most one coordinate: two shared integral
   heights would determine the same grid point. This yields
   empty intersection, a common vertex, or a whole common unit edge.
   [Four-corner test](walls-corners.md) · [Shared faces](walls-pentagrid-faces.md)
4. **Transfer to the one-sided limits.** Each generic model is
   locally finite by the label bounds from the two projections.
   The tile rule tests only its four corners. A tile meeting the
   closed disk of radius $R$ lies in the closed disk of radius
   $R+4$ by the proved distance bound. This lets a single generic
   realization of that larger patch establish coverage, finiteness
   and the corner and intersection assertions locally. Each
   point and each pair of tiles fit in some such patch. Applying the
   uniform four-observation vertex theorem on the same larger disk
   gives the equality of tiles meeting the smaller disk. Tile
   membership requires $i\ne j$, all four vertices and the full
   convex hull. The covering quantifies over every point of the
   plane and the vertex theorem recovers every point of the input
   set as a tile corner. The theorem concerns geometry of the
   unmarked thin and thick rhombs. Edge markings for Penrose
   matching rules and calibration to Hearn's photographed overlay
   remain open. [Tiling](walls-tiling.md) · [Open questions](walls-next.md)

## Exact plate comparison

I regenerated all six SVGs with the pinned Lean toolchain and checked
their SHA-256 hashes against the committed files. I rendered the sixth
with librsvg and inspected the geometry, labels and legend in both panels.

A separate enumeration tested both finite observation families directly
using all five common coordinate residues, their divisibility tests
and exact arithmetic in $\mathbb Z[\varphi]$. The required observation
radius is at most $8\varphi+1<14$, because the extraction inverts the
smallest multiplier and then checks five unit offsets. At stages
12–18 the length budget implies $|P^*(b)|/5\le 2\varphi+5\varphi^{-k}<4$
for an accepted point $P(b)/5$. Removing $h\Omega/5$ for $|h|\le2$
gives $|P(a)|\le16$ and $|P^*(a)|\le6$ for the weight-zero label $a$.
Parseval gives $\sum a_j^2\le116$, so the integer box of radius 10
contains all candidates. For the direct window comparisons the
internal bound is $3$ because $\varphi+1/101<3$. The physical radius
eight and weights $1,2,-2,-1$ give $\sum a_j^2\le30$, covered by
the integer box of radius five.

Both families had 465 points at each stage in radius 14. Each of the
five two-stage intersections retained 465 points, all in the left
residue. The four starts reproduced 246 recovered vertices apiece.
The counts by layer were $(38,83,90,35)$ for even starts and their
reverse for odd starts. The four sets agreed exactly with direct
window tests at the corresponding shifts $\pm1/101$. In radius two,
each parity had 16 points, with ten shared, and both were contained
in the 30-point unshifted closed set.

The sixth plate shows all 190 rhombs with all four corners in the
radius-eight disk for the even patch. It has 65 thin and 125 thick
rhombs. I checked every pair using exact signed components normal
to the edge directions, scaled by $\sin(\pi/5)$. The intervals of
at least one component were weakly separated in every pair. This
allows shared boundaries and certifies disjoint interiors independently
of the global theorem. [Plate and generator](../figures/walls/README.md#6-rhombs-from-four-observations)

## Formal verification

The [public umbrella](../../TDCSG/Walls.lean) exposes the ten
modules. `GIT_ALLOW_PROTOCOL=file caffeinate -i lake build TDCSG`
passed 9,194 jobs with no wall warnings. Lean replayed 20 existing
unused tactic warnings in `CriticalRadius/Eight.lean` and
`CriticalRadius/Twelve.lean`.

| Defining module | Public theorem records |
| --- | ---: |
| `PenroseCoordinates` | 0 |
| `PenroseSlice` | 8 |
| `Pentagrid` | 9 |
| `PentagridCorners` | 8 |
| `PentagridCoverage` | 1 |
| `PentagridFaces` | 6 |
| `PentagridPotential` | 12 |
| `PentagridRhomb` | 8 |
| `PentagridTiling` | 15 |
| `PentagridWindow` | 4 |
| Total | 71 |

I used Lean 4.36.0 and selected these modules in the
[wall replay recipe](referee-report-walls-orbit.md#reproducing-the-replay).
The counts include generated equations that appear as public theorem
records. All 71 records matched `#print axioms` and appeared among 21,344
distinct theorem names in the `leanexport` data. Both checks yielded
only `propext`, `Classical.choice` and `Quot.sound`.
`leanchecker --from-export` accepted the export in an empty default
kernel environment. [Export decoder](referee-report-physics-kernel.md#reproducing-the-replay)

Eight fresh examples using only `import TDCSG` checked the level-two
slice, coverage at shift zero, a generic tiling at shift $1/101$, both
one-sided tilings, the tile vertex theorem, radius-eight observer
recovery, the four-corner identity at $1/101$, and the strengthened
shared-face statement with endpoints in the one-sided point set.

The local `lake test` run passed 4,654 orbit checks with zero
failures. PILean checked 16 animations with zero engine errors
and zero label gaps below three pixels.
