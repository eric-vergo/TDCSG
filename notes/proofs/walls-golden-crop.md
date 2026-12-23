# Counting errors and edits in fivefold photographs

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Use the closed interior order-five disks centred at −1 and 1. The photograph is
the set of distinct signed word endpoints through depth $N$, viewed from its
seed and divided by the chord scale $h$. The Penrose comparator is a similarity
of a unit rhomb tiling whose pairs lie in common closed four-window models.
Write $R=\sqrt{3+\varphi}$ for the first infinite-orbit radius.

## Statements

Fix $0\le\rho$ with $3\rho<r-R$, and $0<\delta<r-R-3\rho$. There is $B\ge1$
such that, at all sufficiently large $N$, one can choose $h$ before the seed
with $2\le N|h|\le2B$. For every seed of norm at most $\rho$, put $L=\delta/|h|$
and $\eta=1/(10^6B^2)$.

1. Every point of the closed $(L-11)$-ball is within eleven of an original
   site of one photograph with no whole-set partner at distance at most
   $\eta$ in the other. Those bad sites lie in the closed $L$-ball.
2. A two-way match in the closed $L$-ball after finite deletions and insertions
   on either side requires at least $(L-11)^2/(11+\eta)^2$ edits. For $L\ge22$
   this gives at least $L^2/576$, or $\delta^2N^2/(2304B^2)$ in physical units.
3. For every comparator scale, at least one side must spend more than
   $1/(2\cdot10^7 B^2)$ times its original closed crop count. With deletions
   alone this yields a positive fraction of original bad sites on one side.
4. If retained sites move by at most $\kappa$ in normalized coordinates, the
   same edit bounds apply when comparing the moved sites on the radius
   $L+\kappa$ crop with tolerance $\eta-2\kappa\ge0$.

## Translated witnesses

The [nine-site test](walls-golden-pair.md) uses two progressions and one
reverse edge test at radius ten. For any target in the $(L-11)$-ball, round it
to a vertex of the auxiliary one-sided set at distance at most $\varphi-1<1$.
Its label $a$ has internal norm at most three. Add $a$ to each witness label.
The same seed-dependent $p$ controls both progressions at every centre.
The internal bounds for the shifted labels are at most fifteen, and every
physical witness lies at distance at most $|h|L=\delta$ from the seed.
In the strict replay at radius $r-\rho$, the affine constant at zero has norm
at most $2\rho+\delta<r-\rho-R$. An internal bound of $62\varphi^k$ therefore
suffices for the replay. For the outer bound, subtract both the progression
label and the shift $a$. With replay depth constant $A$,
$B=4A+15$ suffices. The calculation uses no internal projection of the seed.
The original unshifted witness theorem follows by forgetting the translated
witnesses. [Lean replay](../../TDCSG/Walls/GoldenPairOrbit.lean)

The five outer classes of the photograph each have separation at least
$1/(2B)$. A tested similarity of edge length $s$ has separation at least
$s/4$ and covering radius at most $s$. Packing by disjoint open disks gives
the upper counts $5(1+4BL)^2$ and $(1+8L/s)^2$. Covering the $(L-s)$-ball
gives the lower count $(L-s)^2/s^2$ on the comparator side when $s\le L$.
Each shifted integer progression contains its centre. Those centres cover
the $(L-11)$-ball by unit disks and belong to the original crop. Thus the
photograph count is at least $(L-11)^2$. [Lean packing and coverage](../../TDCSG/Walls/GoldenCropCount.lean)

## Bad sites and edits

A match failure near a translated witness centre supplies a bad site at
distance at most eleven from the original target. The union of the bad sites
covers the $(L-11)$-ball by eleven-disks. Their total count is at least
$(L-11)^2/121\ge L^2/484$. A bad site must be deleted or gain an inserted
partner. Use all edit locations as centres, counting a location at most once
for area and charging the respective operations on both sides. Their disks
of radius $11+\eta$ cover the same inner ball. The area bound counts even an
insertion that supplies arbitrarily many partners. It gives at least
$(L-11)^2/(11+\eta)^2\ge L^2/576$ edits. [Lean edit bound](../../TDCSG/Walls/GoldenCropEdit.lean)

For $s\ge1/(20B)$ the upper counts sum to at most $26046 B^2 L^2$. Allocating
a fraction $1/(2\cdot10^7 B^2)$ on each side permits fewer than $L^2/576$
edits. For $s<1/(20B)$, every retained comparator site in the crop must lie
in an $\eta$-disk around an original photograph site in the $(L+\eta)$-ball
or an inserted photograph site. There are at most $160 B^2 L^2$ such centres
under the edit budgets. By packing, their $\eta$-disks hold at most
$160 B^2 L^2(1+8\eta/s)^2$ comparator sites. Multiplication by $s^2$ makes
this at most $(160/361)L^2$. The comparator coverage lower bound, even after
the allowed deletions, makes the same product at least $L^2/2$. Deleting all
the bad sites from both sets leaves a match, since a bad site could never have
served as a partner. Applying the edit fraction bound to these deletions gives
the stated bad fraction. [Lean fraction and photograph theorems](../../TDCSG/Walls/GoldenCrop.lean)

Theorems `photograph_crop_count`, `photograph_bad_bounds` and
`photograph_edit_lower_bound` apply directly to the full set of distinct
signed-word endpoints. Applying $x\mapsto z+hx$ sends that normalized set
onto the physical depth image (`image_photograph`). The unperturbed
physical tolerance $|h|\eta$ is at least $2/(10^6B^2N)$. Conjugating both
physical and internal coordinates sends the window at $u$ to the window
at $\bar u$ and preserves generic shifts. Each of the two signed real
one-sided limits is itself invariant under reflection. Thus rotations,
translations, positive dilations and reflected similarities of all these
comparators are covered. [Lean reflection](../../TDCSG/Walls/GoldenCropReflection.lean)

With a physical motion bound $m=|h|\kappa$, test the radius $\delta+m$ ball
with partner tolerance $|h|\eta-2m$. The triangle inequality pulls the match
back to the original coordinates. A deletion refers to one original site
even when several moved sites coincide. If the imaging system removes all
sites landing in one pixel at once, count the original sites represented
by that pixel. [Downstream examples and axiom checks](../../scripts/walls/GoldenCrop.lean) ·
[Independent review](referee-report-dimension-crop.md)

A filter that erases or inserts a subquadratic number of original sites
cannot turn the full photograph into a tested Penrose match at the
specified precision. The result does not identify particular bad sites
without a tested comparator. It does not rule out a deliberately selected
Penrose crop, which can occur in the same orbit. Its fixed radius and
inverse-depth tolerance do not specify the sampling or the resolution of
Hearn's observation. Constants can depend on the disk radius, the seed
region and the physical crop radius. A next test is to measure the missing
fraction for an explicit sampling filter and compare it with the fraction
from an optimally aligned comparator at the same scale and depth.
