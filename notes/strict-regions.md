# Minimal strict orbits with interior

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Fix an order $n$ with an infinite group at its critical radius $R$.
A full move is a rotation by a power of
the given root about either centre, starting in that centre's closed
radius-$R$ disk. A strict move starts in its open disk. Their respective
orbits are the full orbit and the strict orbit. Taking all powers permits
reversal with the same disk test.
[Attainment](../TDCSG/CriticalRadius/Attainment.lean) ·
[Strict orbits](../TDCSG/CriticalRadius/StrictOrbit.lean)

Consider compact sets $K$ with the following properties.

1. Every point of $K$ has infinite full orbit.
2. $K$ contains the strict orbit of each of its points.
3. At least one of these strict orbits is infinite.

Such sets exist and every one contains an inclusion-minimal one. The
third condition matters since a single finite strict orbit can satisfy
the first two.

Lean proves [existence and minimality](../TDCSG/CriticalRadius/MinimalStrict.lean). The
[interior results](../TDCSG/CriticalRadius/MinimalInterior.lean)
include closure of the interior, the strict orbit classification and
invariance under full moves. The description by circular arcs and the
claims about varying the radius are written arguments.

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
finite systems tends to infinity. The bound $M$ still works in
$W\setminus K_s$ for $s$ close to $R$.

## Existence and minimality

The full infinite-orbit locus is compact. It lies in the two disks and a
finite orbit bounds nearby orbit sizes by the
[local finiteness theorem](../TDCSG/CriticalRadius/Attainment.lean).
The locus satisfies the three properties by the
[existence of infinite strict orbits](../TDCSG/CriticalRadius/BoundaryFreeOrbit.lean).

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
[Boundary finiteness](../TDCSG/CriticalRadius/StrictOrbit.lean) ·
[Related restricted-orbit construction](../TDCSG/CriticalRadius/RestrictedOrbit.lean)

In a minimal $K$, each infinite strict orbit is dense there. Its closure
has the three properties since strict moves persist on neighborhoods.
Strict moves also preserve interior in both directions. Thus if the
interior is nonempty, every infinite strict orbit lies in it and $K$ is
the closure of its interior. Every boundary point has finite strict orbit.

There are [uncountably many distinct full orbits](../TDCSG/CriticalRadius/MinimalRay.lean)
in $K$ that miss both disk boundaries. Each equals one infinite strict
orbit and has closure exactly $K$. Indeed, the
[boundary avoidance argument](../TDCSG/CriticalRadius/BoundaryFreeOrbit.lean)
inside $K$ allows us to exclude any countable set of seeds. Each full
orbit is countable, so we can exclude the union of any countable list
of orbits.

## Finite paths near a point

In any finite list of paths, the active disk tests pull back to closed
disks with algebraic centres. At a transcendental radius at most two
distinct contact circles pass through a point. Three would determine a
circumradius of algebraic points. Two cannot be tangent, since their
centre distance would be $2R$. Thus a point passing the tests admits
arbitrarily small perturbations making all tests strict, by moving into
the common inward sector. It also admits arbitrarily small perturbations
making every equality fail, by moving into the opposite sector.
[Contact arithmetic](../TDCSG/CriticalRadius/AlgebraicContacts.lean)

If a point has finite strict orbit, list the affine maps obtained on
strict paths from it. There are finitely many, again by the $n$ possible
linear factors. Test both disks at each of their values. Perturb to make
all equalities fail, keeping all strict comparisons. Every new full path
then stays among the listed maps by induction. Hence no such point is
interior to the infinite-orbit locus.
[Lean interior criterion](../TDCSG/Family/StrictInterior.lean)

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
union of intersections of closed disks. Near each boundary point, in
the exit description, the only tests that can vary are the radius-$R$
tests. The finite circle arrangement therefore gives the asserted arcs
and the positive tests put $K$ on their inner sides.

## Moving the radius

Define $K_s$ by the same finite path formula using $U$ and the bound
$N$ at radius $s$. It increases with $s$. We give the required stability
argument to clarify the scope of this finite description.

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

A failure of full saturation of $K_s$ is such a finite test, by checking
one move. So is a point of $W\setminus K_s$ with orbit larger than $M$,
by checking paths of length at most $M$ for $M+1$ distinct values.
Equality of affine evaluations is constant or an equality at an
algebraic point. These failures are absent at $R$ and remain absent.
Upper Hausdorff convergence follows by compactness and the finite closed
path formula. For lower convergence, each $x\in K$ has a path into
$\operatorname{int}U$ that becomes strict at arbitrarily close points.
These witnesses persist for nearby radii, and a finite net suffices.

Finally choose finitely many closed algebraic disks in
$\operatorname{int}K$ so that hitting all of them gives
$\varepsilon$-density in $K$. Such a list exists since $K$ is the
closure of its interior. For each disk the bounded reachability
argument gives a length bound at $R$. The inclusion of $K_s$ in
each corresponding reachability set persists by finite test stability,
with the respective length bound. This proves the uniform density
claim. For any prescribed number of points take disjoint target disks
to obtain the divergence of the minimum size.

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
