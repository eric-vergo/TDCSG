# Hausdorff measure at the first and universal overlap radii

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

## What the Lean theorems give

Use centers $-1,1$, positive orders $m,n$, $N=\operatorname{lcm}(m,n)$,
$H=\mathbb Q(\zeta_N)$ and $d=\varphi(N)/2$. An infinite orbit
requires $d>1$. Write $\sigma=1/(d-1)$. Hausdorff measure here uses
the sum of diameters to the power $\sigma$ with no normalization factor.

* For **every** infinite disk orbit, its closure inside the **open**
  overlap has $\mathcal H^\sigma\ge 1/(2N)$, even after removing
  any prescribed countable family of circles. This includes independent
  radii and either closed or strict motion. A strict path must pass
  every active test strictly. Each finite path has some positive margin.
* At a common radius $r$, the same bound holds inside this closure
  for seeds avoiding **all** radius-$r$ circles with algebraic centers.
  Their closed and strict reachable affine frames agree, their orbits
  are infinite, and no reachable site lies on either rim.
* For every admissible pair, put $F=\mathrm{firstRadius}$,
  $U=\mathrm{overlapSuperRadius}$, $\ell(z)=\max(|z+1|,|z-1|)$,
  and let $f(z)$ be the first radius giving the seed an infinite
  closed orbit. At $r=F$ these seeds all minimize $f$. At order
  seven their $\mathcal H^{1/2}$ measure is at least $1/14$.
  For orders five and ten together their $\mathcal H^1$ measure
  is at least $1/20$.
* If $U^2\notin H$, there are at least $1/(2N)$ units of
  $\mathcal H^\sigma$ of such seeds **locally maximizing** $f$ at
  $U$, with the same allowance for circle deletions. In fact this
  bound holds in the closure of the strict orbit of **each** seed
  with $\ell<U$ and $f=U$. The hypothesis includes transcendental
  $U$. Conversely, a smaller measure forces $U^2\in H$.
  In particular, a countable family of maximizing orbits cannot
  account for that much measure.

The result concerns the closure. A single orbit is countable.
The estimates do not establish algebraicity of the unknown thresholds.

Import [OrbitDimension](../../TDCSG/CriticalRadius/OrbitDimension.lean)
and use the namespace `TDCSG.CriticalRadius.OrbitDimension`.
The main statements are `Exhausted.hausdorff`, `Exhausted.good`,
`first`, `maximum_at`, `maximum`, `maximum_of_transcendental` and
`sq_mem_of_small_maxima`. The [examples](../../TDCSG/CriticalRadius/OrbitDimensionExamples.lean)
specialize to the original equal-order definitions and to mixed orders.
An empty index type means no additional circle exclusions.
[Independent review](referee-report-dimension-crop.md)

## Counting actual sites

[OrbitDimensionRay](../../TDCSG/CriticalRadius/OrbitDimensionRay.lean)
allows any infinite union $V$ of closed orbits from one seed with
radii at most $r,s$. This includes the union over $a<r,b<s$
defining the strict orbit. Start with the seed and join a point to
each site of $V$ in the closed overlap reached by a power of either
rotation. If the reachable set were finite, its full rotation cycles
and the starting seed would contain every orbit in the union.
Indeed, along each path the last change of center is a visit to the
overlap. This argument works with the smaller radii of that path.
The graph has finite degree, hence an injective ray. Drop its first
vertex to keep all remaining sites in the overlap. For strict motion
even the graph with targets required to lie in the open overlap
works by the same argument, since each path uses smaller radii.
The Lean estimate only needs the closed overlap graph.

Color site $x_i$ by the accumulated slope $u_i\in\mu_N$. Each
block has linear part a root of unity and translation $c(1-q)$
with $c=\pm1$ and $q^N=1$. In every complex embedding the translation
has modulus at most two. Subtracting $(u_j/u_i)x_i$ from $x_j$
leaves a cyclotomic integer bounded by $2(j-i)$ in every embedding,
by induction for $j\ge i$. If the colors agree and $j>i$, the
difference $z=x_j-x_i$ is nonzero. The absolute field norm of $z$
is at least one. Keeping the physical embedding and its conjugate
in [CyclotomicSize.one_le_mul_pow](../../TDCSG/CriticalRadius/CyclotomicSize.lean)
gives
$$
1\le |z|\,(2(j-i))^{d-1}.
$$
There is no estimate on the seed. For $N\in\{1,2,3,4,6\}$ the
existing [finiteness theorem](../../TDCSG/Finiteness.lean)
excludes infinite orbits, including the real-root cases.

In [OrbitDimensionCover](../../TDCSG/CriticalRadius/OrbitDimensionCover.lean)
give a set cost $w\ge0$ whenever two visits of one color at $i<j$
satisfy $1\le2(j-i)w$. For a bounded set its diameter to the
power $\sigma$ suffices. Among the first $L$ sites there are at
most $N(1+2Lw)$ visits. Summing over a finite cover and letting
$L$ increase gives $\sum w\ge1/(2N)$. The formal proof chooses
one sufficiently large integer $L$ if the inequality fails.
This applies also to any bounded simple sequence of whole blocks.

## Removing circles without losing the bound

For a continuous real function $g$ put $Z=\{g=0\}$. Assume
$Z\cap(Z-v)$ is finite for every nonzero cyclotomic integer $v$.
For any $w>0$ let $D$ comprise the nonzero cyclotomic integers with
all conjugates bounded by $1/w$. This is a finite symmetric set.
The open set
$$
 W=\{z: |g(z)|<|g(z+v)|\text{ for every }v\in D\}
$$
contains all but finitely many points of $Z$. It has cost $w$,
since two same-color visits with $2(j-i)w<1$ give opposite strict
inequalities using $v$ and $-v$. This is `Colored.avoid`.
For a circle take $g(z)=|z-c|-r$. Two distinct circles of
the same radius intersect in at most two points.

Assign the countably many zero sets positive costs with arbitrarily
small sum. Deleting their open replacements from the compact set
leaves at most countably many extra points beyond what the original
deletions leave. Those points have zero $\mathcal H^\sigma$.
If the remaining measure were too small, choose a countable
diameter cover of low cost from the Hausdorff definition and
thicken each member by a positive radius with summable excess cost.
This is possible also for diameter zero by continuity of $t^\sigma$.
The open sets together cover the original compact set. A finite
subcover contradicts the counting inequality. The full bound
survives in `Colored.hausdorff_avoiding`.

On paper the same hypothesis covers any irreducible nonlinear real
plane algebraic curve. Infinitely many common zeros with a nonzero
translate imply a common factor by elimination, so irreducibility
and equality of highest homogeneous parts force equality of the
polynomials. A polynomial periodic along $v$ is independent of
that coordinate. If it has a real zero, irreducibility then gives
a line. A line without a parallel cyclotomic integer is itself
eligible. Lean proves the general implication and the circle case.

## Arithmetic at a maximum

Let $E$ be the passing set of the [three-block test](critical-fixed-lens.md)
and $A=\sup_E\ell$. The maximum of $\ell$ on $\overline E$ equals
$A$, even if $E$ is not closed.
[OrbitDimensionLens](../../TDCSG/CriticalRadius/OrbitDimensionLens.lean)
proves `FixedLens.three_ties`, `maximizer_mem_field`, `radius_sq_mem`
and `isAlgebraic_radius`. Every largest entry point on $\overline E$
belongs to $H$, and $A^2\in H$.

Indeed every test compares $\ell(z)$ with distance from $z$ to
a cyclotomic integer having conjugate bound seven. Pulling a center
back through a block increases the bound by at most two. Starting
at one, three blocks suffice. Preserving both comparison directions
also preserves corners. The finite list can safely include every
cyclotomic integer with that bound.

At a maximizing point $p$ choose a farthest physical center $a$.
If at most two distinct list centers tie there, call the other
one $b$, taking any $b\ne a$ if necessary. Choose a small translation
$v$ perpendicular to $b-a$ with $|p+v-a|>|p-a|$. One of the two
signs works by the parallelogram identity. The change in squared
distance under translation by $v$ is the same for $a,b$, at every
starting point. For $z,z+v$ close enough to $p$ all strict
comparisons at $p$ persist. Each farthest physical center at
either point was tied at $p$, so $\ell^2$ undergoes precisely
that same change. Thus the ties at $p$ also have identical
comparison signs at $z$ and $z+v$, even if they split at $z$.
A sufficiently close passing $z$ would make $z+v$ pass with
larger entry than the maximum. Consequently three distinct list
centers are tied. Their circumcenter lies in $H$ by conjugation
stability, proving both claims. The three centers need not all
be reached by a physical word from $p$.

[OrbitDimensionStrict](../../TDCSG/CriticalRadius/OrbitDimensionStrict.lean)
proves a second field test. Suppose all nearby seeds are infinite
at $r$ but the strict orbit at $p$ is finite. There are finitely
many strict frames because the slope and image determine a frame.
An active extension of one of these frames at a nearby seed must
either have been strictly active at $p$ or have been tied there.
All strictly inactive extensions have a common positive gap.
If none of the ties is active at the new seed, induction keeps
every closed frame there in the finite list. Hence each nearby
seed lies in a closed radius-$r$ disk through $p$ with center
in $H$. Two such disks cannot cover a neighborhood, by the
perpendicular translation above. Three distinct centers give
$p\in H$ and $r^2\in H$ in `mem_field_of_finite` and `sq_mem_of_finite`.

If $U^2\notin H$, then $A<U$. The fixed-lens extremum supplies a
maximizer with $\ell\le A$. All seeds in the open overlap are
interior to the infinite locus at $U$, so every interior maximizer
has infinite strict orbit. Along a strict path one can replay
both directions at any sufficiently close smaller radius, forcing
$f$ to be constant. Continuity extends the equality to the closure.
At any common radius the [closedness of the infinite locus](../../TDCSG/Supercritical/Stability.lean)
keeps that closure in the infinite locus. Delete every radius-$r$
circle with algebraic center. The remaining seeds avoid all possible
prefix ties since the pullbacks lie in $H$. Their closed and strict
affine frames agree by induction. This proves the assertions at
$U$ and, starting instead with an infinite closed orbit at $F$, at
the minimum. Strict infinitude at $F$ does not supply an infinite
orbit at any smaller radius.

## Perfect sets and translation returns, written proof

Assume $U^2\notin H$. The following gives more recurrence than
the measure estimate alone. Use strict words on their open active
domains, dropping inactive letters. Switch sites lie in the open
overlap. Between sites allow powers of one rotation. This graph is
locally finite and connected from an initial overlap seed to all
its strict overlap sites. An infinite strict orbit has infinitely
many such sites, since one-center cycles are finite. A geodesic
ray exists by finite branching. Consecutive blocks alternate centers,
since two consecutive powers about one center can be shortened.

There are $\eta>0$ and a uniform bound on the gaps between visits
to $\ell<U-\eta$. Otherwise arbitrarily long alternating simple
segments approach $\ell=U$ uniformly. Fix a sufficiently long
prefix and pass to constant block labels and a limit of the starts.
Each internal site of the limiting prefix is a corner or has an
incident turn about its strictly closer center. Its neighboring
site is also on the boundary and has the same closer distance,
so the two distances agree at the two sites. The sites coincide
or are conjugate. A nonidentity power fixing a site fixes only
its center. Sending it to its conjugate constrains it to a line,
hence finitely many points on the two circles. The resulting finite
list is independent of the prefix. More internal sites than the
list size times $N$ give two identical limiting sites with the
same slope. Their prefix affine maps coincide, forcing repetition
on the approximating simple segments as well.

Shrink $\eta$ so $A<U-\eta$. Start with the nonempty compact set
$\{f=U,\ \ell\le U-\eta\}\times\mu_N$. For a strict word with slope
$u$ returning to $\ell<U-\eta$, act by $(p,s)\mapsto(wp,us)$.
This preserves the set by constancy of $f$. Take a minimal nonempty
compact subset $K$ preserved by all these partial maps, using compact
chain intersections. Every orbit in $K$ has infinitely many returns
by the gap bound and is dense there since its closure is preserved
on the open domains. The accumulation points form another nonempty
compact preserved set by local injectivity. Minimality makes $K$
perfect. Its projection is perfect as well by finite fibers and
compactness. In particular there are uncountably many strict orbits.

In the coordinate $x=s^{-1}p$ each map between fixed sheets is a
translation by a cyclotomic integer. Each site has arbitrarily
small nonzero same-sheet returns. For any fixed tolerance their
open domains admit a finite subcover of $K$. The margins may depend
on the tolerance. The return visits on the ray have positive lower
density, so the finite-cover proof gives positive $\mathcal H^\sigma$
on $K$ with the lower bound divided by the gap bound, measuring the
sheets separately. Every nonempty relatively open piece has positive
measure too. Finitely many partial maps into that piece cover $K$
by their domains, and each is an isometry on one sheet.

## The line alternative, written proof

Either $K$ in the $x$ coordinates lies in finitely many parallel
lines of a nonzero cyclotomic direction, or every nonempty relatively
open part of every occupied sheet is Zariski dense, meaning no
nonzero real polynomial vanishes there. If a polynomial does vanish,
choose an irreducible factor vanishing on a nonempty relatively open
piece by finite factorization and Baire. A nonzero same-sheet return
takes a smaller open piece into that piece. Hence the factor and
its translate have infinitely many common zeros by perfection.
The polynomial argument above gives a line parallel to this
translation. Pull it back using the finite cover by maps into the
piece. In the dense alternative, Baire gives a residual set of
points with two coordinates algebraically independent over any
prescribed countable real field.

**In degree $d=2$ the line alternative forces segments.**
Here are details using the other real embedding of $H^+=H\cap\mathbb R$.
Write the lines as $x_0+b_j+t\mathbb R$ with $x_0\in K$, nonzero
cyclotomic integer $t$ and cyclotomic integers $b_j$. Take one
return from $x_0$ on each occupied line and sheet to choose the
offsets, possible by density and separation of the finite lines.
Along the bounded-gap sequence of returns write
$x_i=x_0+b_{j(i)}+t\alpha_i$. The $\alpha_i$ belong to $H^+$ and
lie in a fixed fractional lattice $D^{-1}\mathcal O_{H^+}$, by
clearing the denominator of $1/t$ with one positive integer $D$.
They are bounded in the physical embedding and take infinitely
many values. Consecutive differences come from a finite list
because return gaps are bounded. Their other real coordinates
$\alpha_i'$ are unbounded in at least one sign by discreteness
of the two-embedding lattice. In that sign they approach every
sufficiently far value to within one common step bound.

Take all $\alpha\in\mathcal O_{H^+}$ with physical value in $[0,1]$
and other coordinate far in this sign. Their physical values are
dense there. For an irrational quadratic integer $\theta$ use the
fractional parts of $k\theta$ with the sign of $k$ chosen so
$k(\theta'-\theta)$ goes in the required direction. Choose $i$
with $|\alpha'-\alpha_i'|$ bounded. Then $\alpha-\alpha_i$
is in the fixed fractional lattice and bounded in both embeddings,
so there are finitely many differences. Finitely many translates of
the compact scalar line sections of $K$ cover a dense subset of
$[0,1]$, hence the whole interval. Some section contains an interval.

Choose a relatively open subinterval strictly inside the artificial
lens. Every point of $K$ returns into it. Inverting that word on
a smaller neighborhood gives all neighboring source-line points
strictly inside the lens, because the inverse word is strict and
ends there. Closedness adds the endpoints. A tangent line meeting
the lens in one point cannot be occupied by perfection and finite
line separation. Thus each occupied line in its sheet contains its
entire segment clipped by $\ell\le U-\eta$ in physical coordinates.
This argument uses the bounded gaps and quadratic lattice. Positive
length alone would not imply a segment. A useful next test is whether
these full segments admit strictly smaller-radius infinite paths.
No uniform decrease follows just from the finite return cover.

## Branching and invariant measures, written proof

For an infinite orbit include inverse letters and lift to pairs
of sites and accumulated slopes, starting at $(p,1)$. Each active
generator updates both entries. It is a permutation, since the
active disk is preserved and the inverse letter reverses the slope
change. Inactive moves are loops. In a graph ball of radius $L\ge1$
two distinct vertices of one slope are separated in the plane by
at least $(4L)^{1-d}$ by reversing one path and following the other.
Packing gives growth $O((1+L)^{2(d-1)})$ in the bounded union of
disks. The bound per planar ball of radius $\rho$ is
$O(N(1+\rho L^{d-1})^2)$.

Let $V(L)$ count lifted vertices. For each $j\ge1$ there are
arbitrarily large $L$ with $V(L+j)/V(L)\le1+1/j$. Otherwise
iteration at step $j$ contradicts polynomial growth. Choose these
radii increasing and take a weak limit of the projected uniform
probabilities on their graph balls, using compactness. The lift
matters because a short path in the plane alone may change slope.

If every radius-$s$ graph ball has at least $c s^\alpha$ sites
for $s\ge1$, the lifted balls satisfy the same lower bound by
projection. In a planar $\rho$-ball, distinct vertices of one
slope have graph distance at least $(2\rho)^{-\sigma}/2$.
Thus their graph balls of radius
$s=\lfloor(2\rho)^{-\sigma}/5\rfloor$ are disjoint. Count them
inside the enlarged graph ball and pass to the limit at fixed
small $\rho$ by the open-set inequality. The limit assigns at most
$C\rho^{\alpha\sigma}$ to each such ball. Always $\alpha=1$
works by infinitude and local finiteness. For the full area test,
growth at least $cL^{2(d-1)}$ along just one sequence at one
seed suffices. Divide the planar packing bound by this growth
and pass to a weak limit for an $O(\rho^2)$ bound, hence bounded
density and positive area of the closure. This last sequence need
not be near invariant.

For the near-invariant sequence the limit gives zero mass to every
thin set in the sense of `Thin` above. At fixed $s$ use the open
strict-comparison set with all nonzero short translations of bound
$4s$. The disjoint graph balls of radius $s$ give mass at most
$N/(s+1)$ there. The finitely many exceptions have zero mass by
the ball bound. Let $s$ increase. Both rims are null, so composing
a bounded continuous function with either disk generator gives a
function continuous almost everywhere for the limit. The uniform
lifted measures change in total variation by a quantity tending
to zero under each generator, by the one-step enlargement bound.
Weak convergence now gives an invariant probability for the original
disk generators. At a common radius it gives full mass to seeds
with infinite strict orbit by closedness and deletion of the countable
prefix circles. It need not give full mass to the open overlap.
The weak limit along a simple ray alone gives a ball estimate by
the prefix count, without the invariance conclusion.
