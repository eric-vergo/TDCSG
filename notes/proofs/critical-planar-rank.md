# Planar return rank and varying directions at the first radius

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

## Results and scope

Use centers $-1,1$, a common closed radius and admissible orders $m,n$.
Write $F$ for the first infinite orbit radius, $U$ for the first radius
giving infinite orbits throughout the nonempty overlap, $N=\operatorname{lcm}(m,n)$,
$H=\mathbb Q(\zeta_N)$, $P=H\cap\mathbb R$ and $d=[P:\mathbb Q]$.

1. **At the maximum.** Suppose $U^2\notin P$. In a minimal set of lifted
   maximizers, either the normalized sites lie on finitely many parallel
   lines, or the group of cycle sums below has rational rank at least four.
   An interior patch forces all sheets to be full and $F=U$. The rank
   proof in Lean takes the geodesic return data as hypotheses.
2. **In real degree two.** Every admissible pair has $F<U$. Thus every
   sheet has empty interior whenever the preceding construction applies.
   In the nonlinear case the cycle sums span $H$ over $\mathbb Q$. The
   [strip argument](critical-strip-marker.md) treats the parallel case
   and gives relative degree two for $U^2$ there. The nonlinear case
   still allows a thin maximizing set of full rational rank.
3. **At the minimum.** For equal orders $n>2$, arbitrarily long injective
   switch paths at radii approaching $F$ from above, covered in integer
   coordinates in a fixed integral basis of the switch group by a bounded
   number of tubes of uniformly bounded width,
   force algebraicity and $[\mathbb Q(F):\mathbb Q]\le2\varphi(n)$.
   Every tube may change direction and position at every length. At
   seven the degree bound is twelve. Lean proves the implication.
   Existence of such paths at seven is open.

The two uses of a walk differ. The first result samples strict returns
of maximizing seeds at $U$. The third starts with closed switch
prefixes near $F$ and allows the seed to vary as well.

## From lifted geodesics to finite increments

This part is written. Use the seed threshold $f$, entry radius
$\ell(p)=\max(|p-1|,|p+1|)$ and fixed lens radius $A$ of
[FixedLens](../../TDCSG/CriticalRadius/FixedLens.lean). By
[OrbitDimensionLens](../../TDCSG/CriticalRadius/OrbitDimensionLens.lean),
$A^2\in P$, hence $A<U$. The [strict orbit test](../../TDCSG/CriticalRadius/OrbitDimensionStrict.lean)
gives infinite strict orbits at every $\ell<U$ and preservation of
$f=U$ along strict words from a maximizer.

A lifted vertex is $(p,s)$ with $s\in\mu_N$. A block with linear part
$q$ is any nonidentity power of one turn. Its endpoints must lie in
the open overlap and its target sheet is $qs$. It is reversible. A
strict word joining open overlap points reduces to such a path by
grouping consecutive turns about the same center. Every change of
center takes place inside the open overlap. The infinitely many
strict orbit points give infinitely many overlap vertices since a
final run at one center adds at most $\max(m,n)$ possibilities per
vertex. Finite branching gives a geodesic ray.

**Keep the terminal slope fixed in finite paths.** Shortest paths
between lifted vertices are simple and alternate centers. Combining
two successive powers on the same side preserves the slope and both
endpoints, including the case of an identity product. The uniform
return argument of [Crossing components](critical-strip-marker.md#the-extremum-and-a-uniform-return-bound)
therefore works on arbitrary shortest finite paths as well. Here is
the compactness detail. If the bound failed, take arbitrarily long
alternating simple segments with all $\ell$ uniformly approaching $U$.
On a fixed prefix pass to constant block labels, initial slope and a
converging initial point. Each limiting internal site is a corner or
has a neighboring turn at its closer center. That neighbor has the
same closer distance, strictly below $U$, and lies on the opposite
rim. Equal distances to the two real centers specify a conjugate pair
or a single point. A fixed site of a nonidentity turn is its center,
and the equation taking a site to its conjugate puts it on a line
through the center. These alternatives meet the rims in a finite list.
Take more internal vertices than $N$ times the list size. A repeated
site with repeated prefix slope makes the two prefix affine maps
identical, giving a repetition already on the approximating lifted
paths. This contradiction gives $R_0<U$ and $B\ge1$ with a visit to
$\ell<R_0$ in every $B$ successive vertices.

Choose $\max(1,A,R_0)<R<U$. On
$\{f=U,\ell\le R\}\times\mu_N$ take a minimal nonempty compact set
$K$ preserved by all strict words ending at $\ell<R$. A nested
intersection gives existence. From each point its orbit under these
returns is dense, since closure preserves invariance by openness of
the tests. The return bound supplies an occupied point strictly inside
the core. Start at one such point. Its strict returns to the open core
are dense in $K$, including the boundary.

Use all words of one to $B$ blocks with both endpoints in $K$ and
strictly inside the core. They give a finite graph on the sheets,
with reverse arrows. In $z=s^{-1}p$ each arrow acts by addition of
$v\in H$. Choose a rooted spanning tree in each component, and let
$b_s$ be the sum to sheet $s$ along its tree. In the chart
$e_s(p)=s^{-1}p-b_s$ the adjusted increment is
$v+b_s-b_{s'}$. Let $D$ be the set of adjusted increments. Its
integer span $G$ equals the group generated by cycle sums. Each
increment is a cycle sum by closing with tree paths, and on cycles
the offsets telescope. No common geometric domain for the whole
cycle is required.

Set $Z=\bigcup_s e_s(K_s)$. Consecutive open-core visits on the ray
give a walk in $Z$ with steps in $D$ and infinite range by finite
sheet multiplicity. For each of the dense returns take a shortest
path to the **lifted** endpoint. Its intermediate open-core visits
belong to $K$ by invariance, and successive visits are at distance
at most $B$ blocks. Thus a dense subset of $Z$ is joined to a common
base point by steps in $D$. These are the two inputs of
[`Returns`](../../TDCSG/CriticalRadius/PlanarRank.lean). The second
input matters when passing from a nondense group to lines covering
the entire set.

## What a patch forces

[PlanarRankSheets](../../TDCSG/CriticalRadius/PlanarRankSheets.lean)
uses the equivalence relation generated by actual strict rotations
with a prescribed action on sheet indices. For the lifted graph take
multiplication by the slope. The saturation of open patches is open
by local forward and inverse replay. Recurrence carries any point of
$K$ to an interior patch, if one exists. Reversibility and invariance
then put every $K$ point strictly inside the core in the interior of
its own section. Each occupied open section is both relatively open
and closed in the connected open lens, so it fills that lens.
Already **one** such sheet contains the fixed lens, including a
minimizer of $f$. Thus `first_eq` and `empty_of_gap` need no access
hypothesis from the outer collar.

For all sheets, saturate both the interiors and the complements
inside the open core. These disjoint open sets cover the open $U$
overlap because every point has a ray entering the core. They
therefore give a single color per sheet. A strict word joining two
open overlap points identifies their sheet colors. For either center,
alternation gives such a word consisting of a nontrivial power of
its rotation. A noncentral source can be chosen by openness. On its
circle the overlap is a connected open arc or the full circle. If it
contains two points in the same rotation cycle it contains two
consecutive points of that cycle. Thus the generating turn also
links sheets. The two slope generators generate $\mu_N$, proving
the connectivity used by `Recurrent.full`. Closedness adds the rim
of the core. Replaying a strict word from any outer point into the
full core backwards gives $f=U$ throughout the open overlap.

When every sheet is full, simultaneous multiplication of all sheet
labels by $\zeta_N$ preserves the bounded arrow graph, multiplying
each cycle sum by $\zeta_N^{-1}$. The rational span is therefore
invariant under a primitive rotation. A nonzero increment times the
first $\varphi(N)$ powers gives that many independent vectors.
The geometry establishing access, connectivity and the relabelling
rule is written. The propagation and resulting dimension bound are
in Lean.

## Uniform bounds even when the subgroup varies

Here a proper integer height on an additive group $J\subset\mathbb C$
is a homomorphism $h:J\to\mathbb Z$ such that bounding both $|h|$
and the physical norm leaves finitely many possibilities.

[PlanarRankLinear](../../TDCSG/CriticalRadius/PlanarRankLinear.lean)
proves that a finite list generating a dense group of rational rank
at most three admits such a height. Take a rational basis from the
list. The [small generator theorem](../../TDCSG/CriticalRadius/SmallGenerators.lean)
gives either collinearity, excluded by density, or an ambient group
with proper height. Clearing a common denominator and pulling back
the height gives one on the generated group. Separately, every
bounded part of a nondense group lies in finitely many translates of
one proper real subspace. Apply this to the dense set of endpoints
minus its common base and take closures. Thus in the nonlinear
case $G$ must be dense.

[PlanarRankWalk](../../TDCSG/CriticalRadius/PlanarRankWalk.lean)
proves a uniform form of the rank obstruction. Let $Z$ be compact,
with empty interior and $|z|\le C$ on $Z$. For a walk in $Z$ with
steps in a dense group $J$ having proper height, bound the absolute
height jumps by $L$. The corrections
$$
 E=\{b\in J:|h(b)|\le L,\ |b|\le 2C+1\}
$$
form a finite set. Given a starting point $x\in Z$, choose
$g\in J$ of positive height and $|g|<1$ with $x+g+b\notin Z$ for
every $b\in E$. Indeed finitely many translates of $Z$ cannot cover
a ball, and [large positive heights](../../TDCSG/CriticalRadius/CosetWalk.lean)
approximate every displacement. The exclusions are open in $x$,
so compactness gives a finite choice of $g$ for all starts. At the
first crossing of height $h(g)$ relative to the start, the vertex
would equal $x+g+b$ with $b\in E$, impossible. Negating $h$ gives
the lower bound. Properness now bounds the number of distinct
vertices uniformly. Finite paths are included by adjoining the
zero step and repeating the last vertex.

Hence in the nonlinear case either there is a patch and full
cyclotomic rank, or the empty-interior bound rules out rank at most
three. See `rank_of_relabelling`, `rank_of_gap` and
`span_eq_of_quartic` in [PlanarRank](../../TDCSG/CriticalRadius/PlanarRank.lean).
Changing the origins of finitely many sheets preserves the property
of lying in finitely many parallel lines.

**Higher-rank consequence.** Fix $Z$ compact with empty interior,
a finite step set and a number of cosets. The size bound is uniform
even over *all* dense groups with proper height and all choices of
representatives. [PlanarRankCosets](../../TDCSG/CriticalRadius/PlanarRankCosets.lean)
records the finite table of triples (step, source label, target
label). For each realizable table choose one group and one set of
representatives. Subtracting those representatives gives a walk
on a finite union of translates of $Z$, with steps in the chosen
group. The preceding bound applies, and restoring the labels costs
at most the number of labels in multiplicity. There are finitely
many tables. In particular on a simple lifted geodesic at a strict
gap, sufficiently long runs of sampled visits must escape any fixed
number of cosets of any dense finitely generated rank-three subgroup,
even if chosen after the run is known. This argument does not
require the full return group to have rank three.

## The seven mixed gaps

The four possible $N$ at real degree two are $5,8,10,12$. Equal
orders have strict gaps by [Thresholds](../../TDCSG/Supercritical/Thresholds.lean),
[OverlapMono](../../TDCSG/Supercritical/OverlapMono.lean) and
[SmallOrderAlgebraicity](../../TDCSG/Supercritical/SmallOrderAlgebraicity.lean).
Enumerating pairs of divisors with the required lcm gives the rows
below up to reflection. The word and mask data from the independent
rank review are reproduced in [the replay script](../../scripts/critical-radius/PlanarRank.lean).
An independent integer calculation and the script agree on all
1,748 cell-prefix pairs and all the reported minima.
The slacks are integer lower margins in the scaled tests below.

| $m,n$ | $r$ | Cell-prefix checks | Disk | Return | Height |
|---|---:|---:|---:|---:|---:|
| 3,4 | 4.28 | 366 | 140591518700 | 16022 | 1732002 |
| 3,12 | 3.46 | 224 | 1527573924012 | 124318 | 13562143 |
| 4,6 | 2.82 | 256 | 244319603692 | 28084 | 6464036 |
| 4,8 | 2.82 | 224 | 23322771160 | 78684 | 11656808 |
| 4,12 | 2.82 | 190 | 114131001848 | 28084 | 6464044 |
| 5,10 | 2.35 | 276 | 13887776184 | 20954 | 20499418 |
| 6,12 | 1.99 | 212 | 96164340300 | 2818 | 2365985 |

Each row gives **$F<r<U$**. Here is the written connection from
the integer replay to the first inequality. Put $e_j=\exp(2\pi i j/N)$.
In the chart $p=c(1-z/v)$ start with $c=v=1$ and $z=0.52r$.
Each digit $j$ replaces $(z,v,c)$ by $(2e_j-z,e_j,-c)$.
The physical displacement from $c$ is multiplied by $v/e_j$,
a permitted turn power exactly when the digit change is a multiple
of $N/a$ at order $a$. The test is $|z|<r$. Each word is even,
ending with a digit divisible by $N/n$, so all words concatenate
from the right side. A zero turn power is allowed.

Use scale $10^6$, $R=10^6r$, $C=(0.52+0.10i)R$, $q=R/20$. The
initial square about $C$ of half-width $4q$ contains the starting
coordinate and lies strictly in the disk. Bit $4a+b$ marks the
closed cell with center $C+q((2a-3)+i(2b-3))$ and half-width $q$.
The masks cover all sixteen cells in each row. Each tabulated root
$E_j$ has component errors below one in scaled units. This follows
by squaring the bounds
$1.414213562<\sqrt2<1.414213563$,
$1.732050807<\sqrt3<1.732050808$ and
$2.236067977<\sqrt5<2.236067978$, using
$(\sqrt5\pm1)/4$ and $\sqrt{10\pm2\sqrt5}/4$ at ten.

From the cell center $P$ apply $P\gets2E_j-P$. After step $t$
the component error for every point of the cell is at most $q+2t$.
The script checks positivity of
$$
 R^2-(|P_1|+q+2t)^2-(|P_2|+q+2t)^2
$$
and at the last step $l$, also
$4q-\|P-C\|_\infty-q-2l$. This gives a return to the square.
For $k=3$ at eight and ten, $k=5$ at twelve, the final test is
$$
 \sum_{t=1}^l(-1)^t(3 E_{k j_t,1}-E_{k j_t,2})-4l>0.
$$
Thus every complete word strictly increases
$\Re((3+i)\sigma_k(z))$, where $\sigma_k(e_j)=e_{kj}$.
Indeed the increment is twice the corresponding alternating sum
on the exact roots. The initial coordinate is rational, so this
embedding is defined throughout. The sequence of chart coordinates
is infinite, and the other chart entries have finite range. The
first switch is in the overlap. Since finitely many strict tests
give a common physical margin, the same infinite path works at
one fixed smaller radius without rescaling the square.

For $U>r$ in the rows with $m=3,4,5$ other than $(3,4)$, take the
right center and its left regular polygon. Its nontrivial vertices
are at distance at least $4\sin(\pi/m)$ from the right center,
respectively $2\sqrt3,2\sqrt2,\sqrt{10-2\sqrt5}$, all strictly
above the tested radii. The seed is in both closed disks. At
$(6,12)$ the overlap threshold equals the union threshold and is
at least two. At $(3,4)$, [PlanarRankTrap](../../TDCSG/CriticalRadius/PlanarRankTrap.lean)
proves `trap_three_four` in Lean at $r=107/25$. The seed is
$1-2\sqrt3$. The left cycles on the thirteen listed sites are
$(0,3,4),(2,5,6),(7,10,11),(8,12,9)$ and the right cycles are
$(0,5,1,6),(3,7,8,4)$. Site 1 fails the left test. Sites
$2,9,10,11,12$ fail the right test, with the closest excluded
squared distance $60-24\sqrt3$.

## Varying tubes at the first minimum

[PlanarRankTubes](../../TDCSG/CriticalRadius/PlanarRankTubes.lean)
proves `limit_of_tubes` and `degree_of_tubes`. Use equal orders
$n>2$. For each $m$ choose a switch prefix through vertex $m$
at $F+1/(m+1)$, injective in (pulled-back center, disk label).
Take a fixed additive subgroup $J$ of the plane, a compact
parameter space and projections $w_t:J\to\mathbb R^k$ additive
and continuous in $t$ for each fixed group element. Use at most
$M$ colors on the prefix. For each color choose a parameter $t$
such that all same-color differences $z$ of pulled-back centers lie
in $J$ and satisfy $\|w_t(z)\|\le B$. Only $M,B$ and the family
are fixed. For each $t$ assume some integer height $h$ makes
$(h,z,w_t(z))$ jointly proper, meaning bounded sets have finite
preimages. The height need not depend continuously on $t$.

Reduce $M$ until some length $L$ has no witness with one fewer
color. Every $L$-step window of a longer witness then contains
color zero. Otherwise restricting and relabelling that window
would work at the larger allowed radius for $L$. Keep a binary
flag for that color in [switch prefix compactness](../../TDCSG/CriticalRadius/SwitchPrefix.lean).
The limiting infinite path at $F$ inherits the bounded gaps.
For a fixed finite set of flagged differences, feasible parameters
form a closed set, nonempty by occurrence in one input prefix.
Compactness gives a single parameter for all flagged differences.
Every vertex is within $L$ steps of a flag. Since there are only
finitely many displacements over at most $L$ switches, finitely many
origins suffice for this single projection. Apply
[bounded transverse algebraicity](../../TDCSG/CriticalRadius/BoundedTransverseWalk.lean)
and [the degree theorem](../../TDCSG/CriticalRadius/LineDegree.lean).
The result bounds the actual rational degree, including a separate
proof of algebraicity, which a minimal-polynomial degree inequality
alone would not supply.

[PlanarRankSeven](../../TDCSG/CriticalRadius/PlanarRankSeven.lean)
uses
$$
 z=2\sum_{j=0}^5 b_j\zeta_7^j,\qquad b\in\mathbb Z^6.
$$
In general the switch differences belong to the group generated by
the doubled root powers. This is a finitely generated torsion-free
abelian group, so an integral basis exists. At seven the six powers
are independent and the seventh is minus their sum,
so every switch displacement has unique integer coordinates.
For any line choose a largest direction coordinate $j$, then
normalize its direction $u$ so $u_j=1$, $\|u\|_\infty=1$.
Take $w(b)=b-b_j u$ and height $b_j$. These charts fit the compact
family used by `degree_seven`. Bounding $w$ and the height bounds
all coordinates. Two points within sup distance $C$ of the same
affine line have residual difference at most $4C$. Thus a uniformly
bounded number of such tubes of bounded width implies degree at
most twelve. Coordinates of a switch path are taken relative to
its first center. Passing to a longer prefix at a smaller allowed
radius and truncating shows that an unbounded sequence of lengths
at radii tending to $F$ suffices.

**A geometric consequence in writing.** If $F_7$ is transcendental
or has degree above twelve, fix any perturbation allowance $C\ge0$.
There is an $L\ge2$ such that for every simple switch path at
$r\le F_7+1/(L+1)$, every $L$-step segment has the following
property. Perturb each coefficient vector by at most $C$ in sup
norm, writing the resulting vertices as $q_i$. Then
$$
 \sum_{i=1}^{L-1}\|q_{i+1}-2q_i+q_{i-1}\|_\infty>1/L.
$$
Indeed the negation on a segment puts every velocity within $1/L$
of the first. Summing puts all original points within $C+1$ of one
line, using any line through the start if the first velocity vanishes.
Choose $L$ where `degree_seven` fails to have a one-color witness
with $B=4(C+1)$. Such a failure persists at all larger lengths.
Consequently total variation of the perturbed velocities grows at
least linearly along long paths. The same argument applies to total
turning, measured by variation of unit directions after ignoring
zero steps. The speed is at most $1+2C$ in sup norm since each
original step has entries in $\{-1,0,1\}$. Variation at most
$1/(L(1+2C))$ would put the perturbed path within one unit of the
first direction line by summing the step lengths times that bound.
This permits corners and reversals and does not assume positive drift.

A discriminating test at seven is to minimize the maximum residual
over a prescribed number of direction charts on successive long
near-critical prefixes. Within a label and a chosen largest coordinate
the constraints are linear inequalities in the slopes. Record the
width and the number of labels separately. Stabilization on finite
runs alone cannot certify algebraicity. The universal case has the
complementary test of counting visits outside any fixed number of
dense rank-three cosets.

## Reproduction

Run the following commands at the repository root.

```sh
lake build TDCSG.CriticalRadius.PlanarRankCosets TDCSG.CriticalRadius.PlanarRankSeven TDCSG.CriticalRadius.PlanarRankTrap
lake env lean scripts/critical-radius/PlanarRank.lean
```

The script uses integer guards for the seven positive rows and two
rejections. It tests a rational endpoint and the zero-color edge case.
All twelve displayed axiom checks return only `propext`,
`Classical.choice` and `Quot.sound`. The real interpretation of the
word certificates, six of the seven mixed lower bounds, geometric
inputs to the return theorems and the variation consequence remain
written arguments.
