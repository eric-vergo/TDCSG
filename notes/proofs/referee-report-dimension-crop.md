# Critical orbit measures and fivefold crop edits

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The independent review covers the six `OrbitDimension` modules, the four
`GoldenCrop` modules and the translated-witness change to `GoldenPairOrbit`.
Their public imports, stated constants and downstream examples pass. The
perfect sets, quadratic line alternative and invariant measures have written
proofs. The two constructions make different quantitative claims about the
same disk action. The first measures an orbit closure and the second counts
distinct sites in a finite photograph. [Critical orbit measure](critical-orbit-dimension.md) ·
[Fivefold crop bounds](walls-golden-crop.md)

## Infinite orbits, strict tests and extrema

Write $N=\operatorname{lcm}(m,n)$, $H=\mathbb Q(\zeta_N)$ and
$d=\varphi(N)/2$. The infinite-orbit hypothesis and positive orders exclude
$N\in\{1,2,3,4,6\}$. A union of smaller closed orbits, including the strict
orbit, feeds the same finite-branching overlap argument. For each contributing
orbit a change of center must occur at a site in both of that orbit's disks.
If only finitely many overlap vertices are reachable, the last switch leaves
only their finitely many single-center cycles and the initial seed. The
injective ray therefore uses actual sites and needs no bound on the seed's
conjugates. Whole-block rotations give each color an $N$th root of unity.
Between indices $i<j$ of the same color the nonzero displacement is a
cyclotomic integer with conjugate bound $2(j-i)$. The physical conjugate pair
in the norm gives $1\le |x_j-x_i|(2(j-i))^{d-1}$.

At $\sigma=1/(d-1)$, one color has at most $1+2Lw$ visits among
the first $L$ sites to a set with cost $w=\operatorname{diam}^{\sigma}$.
A finite cover then costs at least $1/(2N)$ in the limit. Mathlib's
`μH[σ]` uses the sum of diameter powers without a Euclidean normalizing
factor. For each circle, the finitely many translates of conjugate bound
$1/w$ leave finitely many exceptional sites where the strict-comparison
neighborhood misses the circle. Opposite translations forbid two visits
of the same color at time separation less than $1/(2w)$ in that open
neighborhood. Assign summable costs to the countable list. The resulting
countable exceptional set is null because $\sigma>0$, and thickening a
putative cheaper Hausdorff cover supplies a finite open cover of the
original compact set. In particular the two actual rim circles can be
removed, giving the open overlap. Their removal is part of the estimate.

At a largest entry point in the closure of the passing set, one physical
center is tied. At most two tied centers would permit a small perpendicular
shift with positive change of squared distance at that point. The two
distances would change by the same amount at every nearby seed. The finite
list of strict comparisons stays strict, and every farthest physical center
at the shifted and unshifted seeds comes from the tied list. This preserves
both comparison directions even when a tie at the limiting point splits on
nearby passing seeds. A passing seed arbitrarily near the limiting point
would shift to another passing seed of larger entry. Three distinct tied
centers on one circle determine its circumcenter over $H$, which is closed
under conjugation. The proof works at non-passing limit points and gives
$A^2\in H$ for the fixed-lens radius $A$. The three centers come from the finite
list of potential comparisons, with conjugate bound seven. The mixed-order
example $(4,6)$ in the earlier review shows why passing-set membership at a
limit would be a stronger assumption. [Nonclosed passing set](referee-report-tangent-lens.md#three-blocks-can-be-necessary)

At a seed with finite strict orbit, its finite active frame list includes
the slopes as well as the image sites. Inactive extensions with a positive
gap stay inactive nearby. Any newly reached closed frame at a nearby seed
must first use a tied extension of the frame list. If all nearby seeds have
infinite closed orbit, the radius-$r$ disks of tied extensions must cover a
neighborhood. One or two cannot do so by the same perpendicular shift.
Thus the seed and $r^2$ lie in $H$. In particular, when $U^2\notin H$,
$A<U$ places a maximizing seed in the open overlap. Every interior
maximizer at $U$ has infinite strict orbit. A strict path replays both ways
at a smaller common radius, so the seed threshold is constant on the path
and its orbit closure by continuity. This replay only certifies a finite
path. At $F$ the positive measure statement gives infinitely many strict
sites from each retained minimizing seed without a common smaller radius
for those sites. At a common radius the countable family of circles with
algebraic centers removes all pulled-back prefix ties. The closed and
strict frames then agree, and closedness of the infinite-seed locus gives
infinitude on the retained part of the closure.

## Written recurrence and measure arguments

An alternating geodesic ray of strict overlap sites has bounded gaps between
visits a fixed positive distance inside the lens. Otherwise longer and
longer boundary-hugging segments limit, after choosing the block labels,
to a long alternating sequence on the two circles. Each internal site is
a corner or has an incident inner-center turn to a point with the same
two distances. A nonidentity rotation can fix only its center. Sending a
point to its conjugate requires one line meeting the rim circles in a finite
set. The possible limiting sites are therefore finite for all fixed labels.
A repeat with the same accumulated slope identifies the two affine prefix
maps, contradicting simplicity for the approximating segments.

On the compact artificial core, words with source in the core and target
in its interior are open partial maps relative to their domains. The
minimal invariant compact set is perfect by bounded-gap returns and local
injectivity. Every nonempty relatively open patch contains the image of
some return from each orbit, using potentially different words. This gives
the finite domain cover used to propagate positive measure and to pull back
a local line to a finite list of parallel lines. For degree $d=2$, the
bounded gaps also bound the change of the other real embedding of the
line coordinate. The physical embedding stays bounded on the compact set,
so its other coordinate must be unbounded in at least one sign. Along that
sign a bounded-step sequence comes within a fixed distance of every far
height. The quadratic integers can approximate every physical coordinate
in an interval with height arbitrarily far in the chosen sign. Boundedness
in both embeddings leaves only finitely many differences with the sampled
sequence, so finitely many translates of compact line sections cover an
interval. One section contains an interval. Inverting strict returns into
its interior propagates local intervals to every interior point on an
occupied line. Closedness extends these intervals to the full clipped
segment in that sheet, and perfection excludes a tangent line with only
one possible point in the core.

For the probability, lift to pairs of sites and accumulated slopes. Two
distinct vertices with the same slope at graph distance at most $2L$ give
a nonzero pure translation with conjugate bound $4L$. This yields
polynomial volume growth and the planar packing bound. Polynomial growth
gives arbitrarily large balls whose fixed-width enlargements have nearly
the same volume. Using them for projected uniform measures permits the
disjoint-ball estimate under a uniform graph growth lower bound, since at
fixed planar scale the graph ball radius is fixed before taking the weak
limit. For the area conclusion, a subsequence of maximal growth at one seed
suffices by direct packing. The invariance argument instead needs the
near-invariant balls. For fixed $s$, the open strict-comparison neighborhood
of a thin set has no two lifts of one slope within graph distance $2s$.
Their disjoint radius-$s$ balls yield mass at most $N/(s+1)$ there.
The finitely many exceptions are null by the small-ball bound. Letting
$s$ grow gives zero mass on the rims, which permits passage through the
discontinuities when taking the limits of the approximately invariant
measures. The probability is supported on the closure in the sense of
giving it full mass. At a common radius almost every point has infinite
strict orbit, with no conclusion that the open overlap has full mass.

## Finite Penrose crop counts and edits

`photograph` takes every signed word of length at most $N$ in the actual
closed action. It forgets the word and counts endpoints as a set. The
strict replay only supplies witnesses in that set. A shift label comes from
rounding to an auxiliary one-sided vertex within one of the requested center.
The bounded internal norm of that label permits shifting all nine witnesses
and rebasing the same five-class outer bound. In this construction $B$ may
depend on $r,\rho,\delta$, and thereafter for each sufficiently large $N$
the chord scale $h$ is chosen before every allowed seed, comparison model,
translation, nonzero dilation or rotation, and the edits. The auxiliary
tiling for the rounding is independent of the comparator. The exact test
needs `RhombTiling S` and `CommonWindow S`. Both generic and the two one-sided
Penrose models qualify, including reflections by conjugating the generic
shift or using reflection invariance of the one-sided set.

For $L=\delta/|h|$ and $\eta=1/(10^6B^2)$, the shifts cover the
$(L-11)$-ball by radius-eleven disks centered at original bad sites in the
closed $L$-ball. Bad means no partner in the entire other set, with equality
at tolerance allowed as a match. Distinct sites of each photograph class
are separated by $1/(2B)$. A comparator at scale $s$ has separation $s/4$
and covering radius at most $s$. Packing and covering therefore give the
crop bounds $5(1+4BL)^2$, $(1+8L/s)^2$ and $(L-s)^2/s^2$, with the last
requiring $s\le L$. The shifted centers themselves give photograph count
at least $(L-11)^2$.

A bad site needs deletion on its own side or a new partner on the other.
Disks of radius $11+\eta$ about the union of the four kinds of edit locations
cover the inner ball. Their number is at most the total cost, even if edits
share locations or one insertion supplies several partners. This gives
$(L-11)^2/(11+\eta)^2\ge L^2/576$ when $L\ge22$. For $s\ge1/(20B)$,
the combined upper count $26046B^2L^2$ makes the claimed fractional budgets
incompatible with that cost. For smaller $s$, the photograph crop of radius
$L+\eta$ and its insertions supply at most $160B^2L^2$ potential centers
of partner disks. Multiplying their packing count by $s^2$ gives at most
$(160/361)L^2$, below the lower count $L^2/2$ for the retained comparator
sites. Both arguments allow insertions outside the crop. Deleting both sets
of bad sites preserves every genuine partner, so the edit fraction also
bounds the bad fraction.

In `CropEdits.apply`, delete original sites, move the retained sites and
insert at the final coordinates. The displacement bound is uniform and
allows noninjective motion. A retained site in the original crop moves into
the radius-$L+\kappa$ crop. Returning a moved pair to the original sets
costs at most $2\kappa$ in distance, so the reduced comparison tolerance
is $\eta-2\kappa$. The affine map $x\mapsto z+hx$ multiplies distances
by $|h|$ and preserves the number of sites and edits. The bounds
$2\le N|h|\le 2B$ give physical tolerance at least $2/(10^6B^2N)$
before perturbation and edit cost at least $\delta^2N^2/(2304B^2)$.
This concerns the unfiltered finite-depth set and leaves selected Penrose
subsets possible.

## Lean verification

The targeted and aggregate builds and `scripts/walls/GoldenCrop.lean` passed.
`lake test` passed all 4,654 self-tests and checked 16 PILean animations.
Fresh examples importing only `TDCSG` derived the first-radius lower bound
at $(3,4)$ with an arbitrary countable circle list, used the closure hypothesis
at $(4,6)$, and verified that the mixed order $(5,2)$ admits a closed rim turn
from $0$ to $2$ at radius one while the strict orbit of $0$ is a singleton.
They also verified an exact tolerance match outside the crop and the image
identity between the normalized photograph crop and the physical depth crop.

The standard axiom audit and empty-kernel replay covered all 111 visible
roots in the reviewed modules, including `GoldenPairOrbit`. There were 82
theorems, 23 definitions, two inductives, two constructors and two recursors.
The printed and exported axiom sets were `propext`, `Classical.choice` and
`Quot.sound`. Lean's default kernel accepted the 483,340,946-byte export.
The root kinds matched among 49,880 theorems, 12,047 definitions, 1,062
inductives, 1,168 constructors and 1,064 recursors.

Reproduce the audit using the earlier export recipe and kind extension.
Select the six `TDCSG.CriticalRadius.OrbitDimension*` modules, the four
`TDCSG.Walls.GoldenCrop*` modules and `TDCSG.Walls.GoldenPairOrbit`. Include
generated public declarations, check them through `import TDCSG`, and pass
their full names to `leanexport TDCSG --`. Run `leanchecker --from-export`
on the output before checking each declaration's exported kind.
[Export recipe](referee-report-physics-kernel.md#reproducing-the-replay) ·
[Kind extension](referee-report-walls-star.md#reproducing-the-replay)
