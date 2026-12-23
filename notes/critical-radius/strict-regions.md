# Minimal strict orbits with interior

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Fix an order $n$ with an infinite group at its critical radius $R$.
A full move is a rotation by a power of the given root about either
centre, starting in that centre's closed radius-$R$ disk. A strict move
starts in its open disk. Their respective orbits are the full orbit and
the strict orbit. Taking all powers permits reversal with the same disk test.
[Attainment](../../TDCSG/CriticalRadius/Attainment.lean) ·
[Strict orbits](../../TDCSG/CriticalRadius/StrictOrbit.lean)

Consider compact sets $K$ with the following properties.

1. Every point of $K$ has infinite full orbit.
2. $K$ contains the strict orbit of each of its points.
3. At least one of these strict orbits is infinite.

Such sets exist and every one contains an inclusion-minimal one. The
third condition matters since a single finite strict orbit can satisfy
the first two.

For minimal strict sets with or without interior, see
[segments and open classes of strict orbit closures](strict-thickening.md).
A finite line cover gives a finite union of segments. In the other case
every increase in radius gives an open neighbourhood of $K$ whose
points share a strict orbit closure.

Lean proves [existence and minimality](../../TDCSG/CriticalRadius/MinimalStrict.lean),
the [interior and full-orbit properties](../../TDCSG/CriticalRadius/MinimalInterior.lean),
the [bounds from below](../../TDCSG/CriticalRadius/MinimalMoving.lean),
[stability of the common-radius disk formula](../../TDCSG/CriticalRadius/MovingSaturation.lean)
and the [two-sided neighbourhood theorem](../../TDCSG/CriticalRadius/MovingNeighborhood.lean).
The description of the boundary by arcs and the extension of the pattern
argument to mixed radii are written proofs outside Lean.

**Theorem.** Suppose $R$ is transcendental and a minimal $K$ has nonempty
planar interior. Then $K$ is a finite union of intersections of closed
disks, is the closure of its interior and contains the full orbit of each
of its points. Its boundary consists of finitely many circular arcs of
radius $R$ with algebraic centres. Locally along each smooth arc $K$ is
on the inside of its circle. The strict orbits in the interior are infinite
and dense in $K$. The strict orbits on its boundary are finite.

There is an open neighborhood $W$ of $K$ and a finite bound $M$ such that
every point in $W\setminus K$ has full orbit of size at most $M$.
In particular $K$ is relatively open and closed in the infinite-orbit
locus.

There are compact sets $K_s$ for all $s$ sufficiently close to $R$,
increasing with $s$, with $K_R=K$. They are saturated for full moves at
$s$, and $K_s$ tends to $K$ in Hausdorff distance. For every $\varepsilon>0$,
all full orbits in $K_s$ are $\varepsilon$-dense in $K$ for all $s<R$
sufficiently close to $R$. In particular the minimum orbit size in these
finite systems tends to infinity. For all nearby $s$, on either side,
$$
 K_s=\{x\in W:|\operatorname{Orb}_s(x)|>M\}.
$$
For $s\ge R$ in this range, $K_s$ is minimal for strict moves. It is
exactly the infinite-orbit locus in $W$. Every full orbit in $K_s$ is
dense there. Every interior point has infinite, dense strict orbit and
every boundary point has finite strict orbit.

## Existence and minimality

The full infinite-orbit locus is compact. It lies in the two disks and a
finite orbit bounds nearby orbit sizes by the
[local finiteness theorem](../../TDCSG/CriticalRadius/Attainment.lean).
The locus satisfies the three properties by the
[existence of infinite strict orbits](../../TDCSG/CriticalRadius/BoundaryFreeOrbit.lean).

For a decreasing chain take its intersection. Only the third property
requires proof. For each positive integer $m$, each member contains
a path of $m$ steps whose prefix affine maps, including the identity,
are distinct. Indeed, take a simple path in an infinite strict orbit,
using finite branching. The existence of such a path using full moves,
with every vertex in that member, is a compact condition on its root.
There are only finitely many words to test and distinctness of the
affine maps is independent of the root. Intersect these compact
conditions over the chain and over $m$. The finite intersection property
gives a single root with such paths for every length in the intersection.
Here a word for a fixed length may first depend on the member, but
the nested nonempty finite sets of possible words have common intersection.

At the root at most $n$ distinct affine maps give any one value since
their linear factors are $n$th roots of unity. The component by full
moves staying in the intersection is therefore infinite. It contains
a simple ray. Each full orbit meets the two boundary circles in only
finitely many points, so a tail is strict and gives the third property.
This proves the claim about minimality by the chain principle.
[Boundary finiteness](../../TDCSG/CriticalRadius/StrictOrbit.lean) ·
[Related restricted-orbit construction](../../TDCSG/CriticalRadius/RestrictedOrbit.lean)

In a minimal $K$, each infinite strict orbit is dense there. Its closure
has the three properties since strict moves persist on neighborhoods.
Strict moves also preserve interior in both directions. Thus if the
interior is nonempty, every infinite strict orbit lies in it and $K$ is
the closure of its interior. Every boundary point has finite strict orbit.

For every $x\in K$, the [part of its full orbit inside $K$](../../TDCSG/CriticalRadius/MinimalInteriorIsolation.lean)
is dense in $K$. Indeed, the orbit restricted to $K$ is infinite and
contains a point with infinite strict orbit. In the case of full
invariance this says that the full orbit itself has closure $K$.

There are [uncountably many distinct full orbits](../../TDCSG/CriticalRadius/MinimalRay.lean)
in $K$ that miss both disk boundaries. Each equals one infinite strict
orbit and has closure exactly $K$. Indeed, the
[boundary avoidance argument](../../TDCSG/CriticalRadius/BoundaryFreeOrbit.lean)
inside $K$ allows us to exclude any countable set of seeds. Each full
orbit is countable, so we can exclude the union of any countable list
of orbits.

## Uniform visits without an interior assumption

Let $U$ be any open set meeting $K$. There are $t<R$ and integers
$j,M$ such that for every $t\le s\le R$, if a full orbit at $s$ is
**contained in $K$** and has more than $M$ points, each of its points
can reach $U$ in at most $j$ forward generator moves. This
[uniform bound](../../TDCSG/CriticalRadius/MinimalAvoidance.lean) holds
even when $K$ has empty interior and needs no transcendence assumption.
For $s<R$ the containment condition follows from starting in $K$,
since every move at $s$ is strict at $R$.

Remove the points that can reach $U$ using a bounded number of moves
at a radius strictly below a chosen cutoff less than $R$. The remainder
is compact. As the length bound increases and the cutoff rises to $R$,
these sets decrease to the points whose strict orbits miss $U$. If
none of the remainders had a uniform bound on the sizes of orbits
restricted to it, compactness would give an infinite restricted orbit
in the intersection. Boundary avoidance would then give an infinite
strict orbit there. Density in $K$ rules this out.

Choose a remainder with bound $M$. From any point in a full orbit of
size greater than $M$, at least $M+1$ distinct points are reachable
within $M$ moves. If all paths of that length or shorter stayed in the
remainder, the orbit restricted to it at radius $R$ would exceed its
bound. A first exit gives a short continuation to $U$ at the current
radius, provided it is at least the chosen cutoff.

Cover $K$ by finitely many balls of radius $\varepsilon/2$ centred in
$K$. Taking maxima of the three bounds for those balls gives a
[uniform length bound for $\varepsilon$-density](../../TDCSG/CriticalRadius/MinimalMoving.lean).
For every sufficiently large orbit contained in $K$ and every starting
point on that orbit, the points reachable within this bound come within
$\varepsilon$ of every point of $K$.

## Finite paths near a point

In any finite list of paths, the active disk tests pull back to closed
disks with algebraic centres. At a transcendental radius at most two
distinct contact circles pass through a point. Three would determine a
circumradius of algebraic points. Two cannot be tangent, since their
centre distance would be $2R$. Thus a point passing the tests admits
arbitrarily small perturbations making all tests strict, by moving into
the common inward sector. It also admits arbitrarily small perturbations
making every equality fail, by moving into the opposite sector.
[Contact arithmetic](../../TDCSG/CriticalRadius/AlgebraicContacts.lean) ·
[Strict perturbations](../../TDCSG/CriticalRadius/DiskSigns.lean)

If a point has finite strict orbit, list the affine maps obtained on
strict paths from it. There are finitely many, again by the $n$ possible
linear factors. Test both disks at each of their values. Perturb to make
all equalities fail, keeping all strict comparisons. Every new full path
then stays among the listed maps by induction. Hence no such point is
interior to the infinite-orbit locus.
[Lean interior criterion](../../TDCSG/Family/StrictInterior.lean)

Fix $x\in K$ and a closed disk $U$ of positive radius with algebraic
centre and radius contained in $\operatorname{int}K$. In the full orbit
of $x$ let $T$ be the set of points with finite strict orbit. This set
is finite. Indeed, if the orbit meets either boundary circle, it is the
union of the strict orbits of its finitely many boundary points.
Otherwise it is a single infinite strict orbit.

List all affine maps of full paths from $x$ into $T$. Near $x$, every
disk test at a listed map that fails at $x$ still fails. Define an exit
to be a full path at $x$ of length at most $n|T|$ that first leaves $T$
at its last point. If $x\notin T$, use just the empty path as exit.
There are finitely many exits. Near $x$ any full orbit of size greater
than $n|T|$ must admit one of these exit words. Indeed, until the first
step leaving the list, the new path uses moves valid at the listed maps
at $x$. There are at most $n|T|$ listed maps. A shortest path leaving
the list cannot repeat an affine map, as the intervening steps could be
deleted. The same argument with strict moves at the nearby point applies
if its strict orbit is larger than $n|T|$.

There is an exit into $K$. Approximate $x$ by interior points of $K$,
each of which has an infinite strict orbit. Take first exits on strict
paths and pass to a fixed path along a subsequence. Its endpoint at
$x$ lies in $K$ by closedness. That endpoint has infinite strict orbit
and hence admits a strict continuation into $\operatorname{int}U$.

It follows that every $x\in K$ admits a full path into
$\operatorname{int}U$. For any $y$ in its full orbit concatenate a
path back to $x$ with this path. Small perturbations make it strict,
still ending inside $U$. Reversing the strict path and taking a limit
gives $y\in K$. This proves full saturation. Now **every** exit at $x$
ends at a point of $K$ with infinite strict orbit. Append a fixed strict
continuation into $\operatorname{int}U$ to each. On a sufficiently small
neighborhood of $x$ each continuation still works whenever its exit is
valid. Thus throughout that neighborhood every point either has full
orbit size at most $n|T|$ or reaches $U$ within a fixed number of steps.
Only points in $K$ can reach $U$.

Compactness gives uniform bounds $M,N$ on the size in the first case
and the length in the second. We may take $W$ to be a finite union of
open disks with algebraic centres and radii. Globally $K$ equals the
set of points reaching $U$ by full paths of length at most $N$. The
same holds using $\operatorname{int}U$. This expresses $K$ as a finite
union of intersections of closed disks.

## Moving the radius

### Moving all disk radii together

There is a [single finite family](../../TDCSG/CriticalRadius/MinimalMoving.lean)
$\mathcal T$ of finite sets of algebraic centres, an integer $m$ and
a cutoff $t<R$ for which
$$
K_s=\bigcup_{B\in\mathcal T}\bigcap_{a\in B}\overline B(a,s)
=\{x\in K:|\operatorname{Orb}_s(x)|>m\}\qquad(t\le s\le R).
$$
Here $\operatorname{Orb}_s(x)$ is the full orbit at radius $s$.
Every disk in the formula has radius $s$. At $s=R$ the set is $K$
because all full orbits from $K$ are infinite.

For the proof, take a finite intersection $V_R$ of radius-$R$ disks
with algebraic centres that has nonempty interior and lies in
$\operatorname{int}K$. Such intersections can be fitted inside any
open neighbourhood by [separating a point from the exterior](../../TDCSG/CriticalRadius/MinimalInteriorWords.lean)
and taking a finite subcover. Let $V_s$ use the same centres at the
smaller radius. Fix $v<R$ so a point interior to $V_R$ still passes
all tests strictly at $v$. Thus for $v\le s\le R$ we have
$U_0\subseteq V_s\subseteq V_R$, with $U_0$ a fixed nonempty open set.

Apply the uniform visit bound to $U_0$. Conversely, on the compact
target $V_R$ every strict orbit is infinite. Any prescribed finite
number of distinct strict images persists on a neighbourhood at some
smaller radius. Compactness gives [uniform growth of the orbit
sizes](../../TDCSG/CriticalRadius/MinimalLargeOrbits.lean) throughout
$V_R$ as $s$ increases to $R$. In particular all orbits reaching
$V_s$ exceed the visit bound $m$ for $s$ sufficiently close to $R$.
Full invariance at $R$ keeps them inside $K$. Thus $K_s$ consists
exactly of the points reaching $V_s$ within the fixed visit length.
Pulling the disk tests back along the finitely many words gives
$\mathcal T$.

The sets are nonempty, compact, increasing with $s$ and invariant
under all moves at $s$. Growth on $V_R$ transfers to every orbit
in $K_s$. The uniform density bound above now applies to **all** of
these orbits, with a length bound depending on $\varepsilon$.
Since $K_s\subseteq K$, even one such orbit gives convergence of
$K_s$ to $K$ in Hausdorff distance. On $W\setminus K$, decreasing
the radius preserves the exterior size bound at $R$. On $K\setminus K_s$
the formula supplies the bound $m$. Choose $M$ to dominate both bounds.
Then $M$ works throughout $W\setminus K_s$.

For any fixed closed disk $U$ of positive radius in $\operatorname{int}K$,
the same uniform visit argument applies to $\operatorname{int}U$.
The growth bound holds uniformly on $U$, so $U\subseteq K_s$ for all
$s<R$ sufficiently close to $R$. Every orbit in $K_s$ reaches $U$
within a common length bound there.

### The boundary arcs

Here is the written argument for the arcs. The finitely many circles in
the formula for $K$ contain its boundary, since off the circles all
tests are locally constant. Merge duplicates and cut at all intersection
points. Along an open arc each other test is constant. The formula is
increasing in each disk test, so an arc lying in the boundary has $K$
on the inner side. Entire circles with no intersection points can be
treated the same way. The boundary is closed, so it contains the endpoints
of the boundary arcs. No additional isolated vertex is possible. A small
punctured disk around such a vertex is connected, hence either entirely
in the interior or entirely outside $K$. In the first case the vertex
itself belongs to the closed set $K$, so the whole disk lies in $K$
and the vertex is interior. The second case contradicts $K=\overline{\operatorname{int}K}$.

## Extending above the critical radius

Use the same formula for $K_s$ on both sides of $R$. For finitely many
algebraic centres, the [set of patterns](../../TDCSG/CriticalRadius/DiskStability.lean)
of passes and failures of the closed disk tests is constant near $R$.
For a pattern at $R$, first perturb a witness to make every comparison
strict. It then works at all nearby radii. Conversely, take witnesses
at radii tending to $R$. Unbounded witnesses can only give the pattern
with every test failing along a subsequence. For a bounded subsequence,
pass to a limit and perturb so the weak comparisons become strict in
the required directions. The finite number of patterns gives a common
neighbourhood. The perturbation works locally at every nearby radius
too, since for these centres only finitely many radii can give a tangency
or a triple contact.

Thus two such formulas agreeing at $R$ agree at every nearby radius.
To check full invariance of $K_s$, test whether a seed reaching $K_s$
in one forward move must lie in $K_s$. Pulling back through each
generator gives another finite formula of the same kind. The inclusion
holds at $R$ and persists. It gives forward invariance of the complement,
hence full invariance since both generators have finite order.

For the same reason the bounded reachability description with target
$V_s$ persists. Compactness gives $V_s\subseteq\operatorname{int}K$
near $R$. Indeed, any sequence of counterexamples at radii tending to
$R$ stays in a bounded disk and a limit point belongs to $V_R$. This
argument works for each of the finitely many intersections in $K_s$,
so $K_s$ stays inside every prescribed open neighbourhood of $K$ for
all sufficiently close $s$.

For each nearby $s$, strict perturbation gives
$$
 \operatorname{int}K_s=\bigcup_{t<s}K_t,\qquad
 K_s=\overline{\operatorname{int}K_s}.
$$
For the first equality, perturb an interior point within the interior
so that all its equalities fail. Some intersection in the formula then
uses only tests that already passed strictly at the original point.
The converse follows by enlarging the disks. For the second equality,
perturb to make each passing test strict. Thus each interior point
reaches $\operatorname{int}K$ by a **strict** path at $s$, by applying
bounded reachability at a slightly smaller radius.

These facts also give [Hausdorff convergence on both sides](../../TDCSG/CriticalRadius/MovingNeighborhood.lean)
without using orbit density. Given $\varepsilon>0$, take the open
$\varepsilon$-neighbourhood of $K$ to control distances from $K_s$
to $K$. For the reverse direction, cover $K$ by finitely many balls
of radius $\varepsilon$ centred in its interior. Each centre belongs
to $K_t$ for some $t<R$. Once $s$ exceeds all those cutoffs, all the
centres belong to $K_s$.

Now let $s\ge R$. Every point of $K_s$ reaches $\operatorname{int}K$
by a full path, and every full orbit meeting $K$ stays in $K_s$.
In particular these orbits are infinite. For an interior point of $K_s$,
the strict path into $\operatorname{int}K$ shows that its strict orbit
closure contains $K$ by density at $R$. The closure is invariant under
strict moves at $s$. Reversing the strict paths from the other interior
points puts the whole interior of $K_s$ in the closure, hence all of
$K_s$. Every infinite strict orbit in $K_s$ meets the interior since a
full orbit meets each circle in only finitely many points. This proves
[minimality and density](../../TDCSG/CriticalRadius/MovingSaturation.lean).
The full orbit of a boundary point is dense as well, by its path into
$\operatorname{int}K$.

## A uniform bound outside the moving set

Restrict paths to the closed complement of $\operatorname{int}K$.
At $R$ every restricted orbit from $K$ is finite. It lies in a single
full orbit and, by full invariance, on the boundary of $K$. Any orbit
meets that boundary in only finitely many points.

For a fixed seed, finiteness of a restricted orbit persists at slightly
larger radii. The finitely many failed tests at its points still fail.
At one such larger radius, the local bound for restricted orbit sizes
therefore applies on a neighbourhood of the seed. A finite cover of
$K$ and monotonicity in the radius give a
[uniform size bound](../../TDCSG/CriticalRadius/MovingExterior.lean) on
an open neighbourhood $W$ for all nearby radii. In particular any larger
full orbit starting in $W$ meets $\operatorname{int}K$.

Take $M$ at least this bound and the cutoff $m$ from below. Near $R$,
$K_s\subseteq W$ and every orbit from $K_s$ has more than $M$ points,
by uniform growth below and infinitude above. Conversely, a larger
orbit from $W$ meets $\operatorname{int}K$. Its point there lies in
$K_s$ by the formula from below when $s<R$, and by $K\subseteq K_s$
otherwise. Invariance now puts the whole orbit in $K_s$. This gives
[one bound on both sides](../../TDCSG/CriticalRadius/MovingNeighborhood.lean).

## The threshold of an individual seed

Write $f(x)$ for the least radius at which the full orbit from $x$ is
infinite. This [seed threshold](../../TDCSG/CriticalRadius/SeedThreshold.lean)
exists for every point and has minimum $R$. Increasing the radius by
the distance between two seeds transports an infinite orbit to the
second seed, so $f$ is $1$-Lipschitz. At $s=f(x)$ the strict orbit of
$x$ lies in the level set $f^{-1}(s)$, as does its closure. A strict
path already works a little below $s$, and at every larger radius its
two endpoints have the same full orbit.

Two [contact tests](../../TDCSG/CriticalRadius/SeedThreshold.lean) apply
without assuming that the seed lies near $K$. If its strict orbit at
$f(x)$ is finite, a strict path must reach a disk boundary. Otherwise
every full move from that strict orbit would be strict or fix its
starting point, contradicting infinitude of the full orbit. Pulling
back the boundary gives $f(x)=|x-a|$ for an algebraic integer $a$ in
the rotation field. At a local minimum of $f$, the disk of radius
$f(x)$ about $x$ is a smallest enclosing disk for all
[active test centres](../../TDCSG/CriticalRadius/EnclosingDisk.lean),
obtained by pulling back each available disk test to the seed. If a
smaller disk enclosed them, interpolating between the two disks would
transport infinitude to nearby seeds at smaller radii.
A transcendental value at such a minimum therefore requires a
transcendental contact in the closure of the active test centres.

Choose $b>R$ within the range of stability and shrink $W$ to
$\operatorname{int}K_b$. This contains $K$, and $f\le b$ throughout it.
The [local sublevel formula](../../TDCSG/CriticalRadius/SeedNeighborhood.lean)
for $x\in W$ is
$$
 f(x)\le s\quad\Longleftrightarrow\quad R\le s\text{ and }x\in K_s.
$$
Here $K_s$ denotes the finite disk formula at any real $s$. In the
interval $R\le s\le b$ this follows from the infinite-orbit description.
Above $b$ both sides hold by monotonicity, and below $R$ both are false.
In terms of distances this reads
$$
 f(x)=\max\left(R,\min_{B\in\mathcal T}\max_{a\in B}|x-a|\right).
$$
The family is nonempty since $K$ is. An empty $B$ would make
$K$ the entire plane, contradicting compactness. On $W\setminus K$
one of the distances attains the threshold.
In particular an algebraic seed in $W\setminus K$ has algebraic threshold.

For $x\in W\setminus K$, put $s=f(x)>R$. The point belongs to $K_s$
but to no $K_t$ with $R\le t<s$. The interior formula makes $x$ a
boundary point, so its strict orbit at $s$ is finite. On $K$ the
threshold is $R$. Thus throughout $W$ the strict orbit at a seed's own
threshold is infinite exactly on $\operatorname{int}K$.

Within $W$, the local minima of $f$ are precisely the points of $K$,
and its local maxima are precisely the points of $\operatorname{int}K$.
Indeed, at a point outside $K$ the nearby interior points of $K_{f(x)}$
have smaller thresholds. At any boundary point of $K_{f(x)}$, nearby
points outside that set have larger thresholds. Inside $K$ the value
is the absolute minimum, and in its interior $f$ is locally constant.

## Fixed and moving tests

The following mixed-radius extension is a written argument outside Lean.
Any finite Boolean combination of disk tests with algebraic centres and
radii either algebraic or equal to $s$, and equality tests at fixed
algebraic points, has stable nonemptiness near $R$. A sign pattern
occurring arbitrarily close to $R$ has witnesses converging after passage
to a subsequence, unless they escape to infinity, where all tests are
fixed. At a limit outside the moving circles keep the fixed tests by
using the witnesses themselves. A point on a moving circle cannot be
algebraic. After removing duplicates, at most two circles pass through
such a point and they cross transversely. Indeed, two fixed circles
would give algebraic coordinates, and two moving circles and one fixed
circle would put the point on an algebraic perpendicular bisector and
a fixed circle, again impossible. A tangency would give an algebraic
radius. The one or two squared distance differences at the contact are
local coordinates, completed by a linear coordinate if necessary. All
nearby sign patterns of those tests can be realized at $R$ and at every
sufficiently close radius, keeping all other tests unchanged. This also
proves persistence of a witness at $R$.

This allows fixed target disks and equality tests in the same argument.
For example, whether $M+1$ distinct values are reachable in at most $M$
moves is a finite Boolean condition. Equality of two affine evaluations
is constant or is equality of the seed to a fixed algebraic point.

## Scope

At a transcendental critical radius, [a single recurrent switch
ray](recurrent-rays.md#physical-orbits-in-a-minimal-strict-set) in any
minimal $K$ gives both tripods and directional bridges. Every arm
eventually evaluates into a strict orbit dense in $K$. This statement
concerns the points reachable from an arm by **all strict moves**.
The closure of the evaluations along the arm itself could be smaller.

Likewise, a minimal family of two-sided limits of spanning-tree paths
can have a smaller position set. An open patch in that position set
would give [finite isolation](critical-tree-words.md). The argument here
does not give such a patch or exclude minimal strict sets with empty
interior.
