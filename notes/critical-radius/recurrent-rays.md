# Recurrent switch rays and branching

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Fix $n>0$ and an injective switch ray $(a_i,c_i)$ at phase $p$ and
radius $r$. Here $a_i$ is a pulled-back centre, $c_i$ is a physical
label and $p-a_i$ is the offset.

## Recurrent limits

[Every ray has a uniformly recurrent limit](../../TDCSG/CriticalRadius/RecurrentRay.lean)
at the same phase and radius. Its full sequence of labelled states is
in the closure of the shifts starting beyond any given index. For any
finite block of the limit and any $\varepsilon>0$, arbitrarily late
blocks of the original ray have exactly the same labels and differ by
one translation of norm less than $\varepsilon$. On the recurrent ray
itself the visits to such translated copies have bounded forward gaps.

Indeed, each fixed lag has only finitely many possible displacements.
Consequently a limit preserves every finite pattern of relative positions
and labels, including the absence of collisions. The shift orbit closure
is compact by the closed disk bound and finiteness of the labels.
In a minimal nonempty compact invariant subset, every orbit is dense.
For each open set meeting this subset, its shift preimages cover the
subset. A finite subcover gives the bound on the gaps.

## Critical offsets from displacements

At $r=R=\operatorname{criticalRadius}(n)$, the
[one-sided displacement sequence determines the offset](../../TDCSG/CriticalRadius/RayItinerary.lean).
For every $\varepsilon>0$ a common initial block of $L=L(n,\varepsilon)$
steps forces starting offsets to be less than $\varepsilon$ apart.
The comparison block only needs to be active at radius $R$.

Translate the comparison block so that its pulled-back centres coincide
with those of the first block. If the phases are at least $\varepsilon$
apart, the [midpoint estimate](../../TDCSG/Family/Separation.lean) keeps
the whole block active at radius $\sqrt{R^2-\varepsilon^2/4}$.
For $0<\varepsilon\le 2R$ this contradicts the
[uniform subcritical bound](../../TDCSG/CriticalRadius/MandatoryDetours.lean)
once the block is long enough. Larger separations are impossible even
at the first centre.

## A common infinite past

[Two bi-infinite walks in the limit set](../../TDCSG/CriticalRadius/RayFork.lean)
agree at every index $j\le 0$ and have distinct centres at index one.
Every forward tail of each walk is a limit of arbitrarily late shifts
of the original ray. The preceding centre and the two succeeding centres
are pairwise distinct, since their labels are equal and each walk is
injective. The two forward continuations **may meet again**.

This works at every radius admitting the ray. Take two arbitrarily close
translated copies of a long block. They cannot remain translates forever.
At the stride between the two starts, repeated translation would either
leave the bounded disk or repeat a state. Move both starts forward to
the last matching state before the first different step. As the block
length grows and the translation tends to zero, compactness gives a
common past. The outgoing steps stay distinct in the limit because their
possible displacements form a finite set.

## Preferred rays and rejoining branches

An infinite switch walk in a prescribed set of allowed centres starts a
[preferred ray](../../TDCSG/CriticalRadius/PreferredSwitch.lean). Every segment
is shortest among active paths with the same labelled endpoints. A fixed
order on displacements determines the first step among shortest paths.

Suppose two limiting blocks have the same labelled endpoints. A block can
compete with the other if every boundary centre it visits also occurs in
the other block. Take a sufficiently close translated copy of the other
block on the original ray. Under the same translation, the competing
block's strictly active centres stay active. Its boundary centres are
active because their translates already occur in the copied block. These
matches need equality of the pulled-back centres and can use any label.

The same translation makes all suffixes of the competing block active.
If the two boundary sets coincide, comparing both ways first forces the
lengths to agree. After each shared state, both comparisons force the
same next displacement. The alternating labels therefore give
[identical labelled blocks](../../TDCSG/CriticalRadius/RayRejoin.lean).

In particular, the two forward tails of a preferred ray's limiting fork
are disjoint as labelled states or some rejoining pair of branches has a
boundary contact strictly between the fork and the rejoin. A fork with
such a rejoin forces a contact on the shorter branch, with the first
displacement breaking ties. Each argument works both in the full plane
and on finitely many parallel lines. On those lines, a translation
joining two allowed centres and smaller than the separation of the
heights preserves every allowed line.

## Synchronization near a common state

At the critical radius, [arbitrarily close late starts fail
midpoint synchronization](../../TDCSG/CriticalRadius/RaySync.lean). Two
blocks synchronize when they end with the same displacement and label
and one stays active at the smaller midpoint radius. If nearby starts
always synchronized this way, their fixed separation would allow the
blocks to be chained into a walk at that smaller radius.

Passing to simultaneous limits gives two distinct first steps from a
common state. At any labelled rejoin, [each branch contains a boundary
centre absent from the other](../../TDCSG/CriticalRadius/RayResynchronization.lean).
A boundary centre shared by the branches stays active at the midpoint
radius of the nearby starts because both approximating centres occur on
the original ray. Strict interior centres stay active by continuity.

The [bounded synchronization
alternative](../../TDCSG/CriticalRadius/SyncLimits.lean) ignores activity at
the midpoint radius. Either all sufficiently close late starts
synchronize in bounded length or two limits from a common state have
disjoint positive tails. In a preferred ray's limit, a [regular open
patch](../../TDCSG/CriticalRadius/SyncPatch.lean) is available for any such
length bound. The patch avoids the finitely many circle tests for all
short displacements. Aligned blocks passing through the patch can be
translated to each other's starts while remaining strictly active and
within the restriction. Preferred comparison then makes the aligned
blocks agree.

On a recurrent critical ray, [uniform synchronization together with a
regular patch forces algebraicity](../../TDCSG/CriticalRadius/SyncCosets.lean).
Each small same-label displacement can then be realized by a bounded
change of index at visits to that patch. The coset argument uses these
realizations to obtain algebraicity. Hence [every preferred
critical ray and every late-shift limit of one has disjoint limiting
positive tails](../../TDCSG/CriticalRadius/PreferredLimits.lean) if the
critical radius is transcendental. This applies to the unrestricted
graph and to the graph restricted to finitely many parallel lines.

## Approach sides on parallel lines

On finitely many parallel lines, sufficiently close translations
approaching a limiting block run along the lines. Arbitrarily late
approximations can avoid the zero translation by injectivity. Thus some
side approaches each block arbitrarily closely. If two blocks with the
same labelled endpoints approach from the same side, a translation of
one block with smaller magnitude than an active translation of the
other keeps the second block active by convexity. Comparison in both
directions gives [at most two histories at any
radius](../../TDCSG/CriticalRadius/ParallelRejoin.lean). If the common
starting centre is on the boundary, opposite approach sides would
place it strictly inside the disk, so there is at most one history.

## Disjoint continuations for every critical ray

[Uniform synchronization on any critical switch ray forces
algebraicity](../../TDCSG/CriticalRadius/RayLimits.lean). More precisely,
suppose there are $\varepsilon>0$ and $M,N\in\mathbb N$ such that
whenever $i,j\ge N$, $c_i=c_j$ and $|a_i-a_j|<\varepsilon$, we can
advance by $m,k$ steps respectively, with $1\le m,k\le M$, so that
$$
c_{i+m}=c_{j+k},\qquad a_{i+m}-a_i=a_{j+k}-a_j.
$$
Then $R$ is algebraic over $\mathbb Q$. It also suffices for a single
limit of late shifts to satisfy this condition.

Consequently, if $R$ is transcendental, **every critical ray** has two
limits from a common labelled state whose positive tails share no
labelled state, even at different indices. This follows from the
[bounded synchronization alternative](../../TDCSG/CriticalRadius/SyncLimits.lean).
The same conclusion applies to every limit of late shifts. At prime
power orders [even the pulled-back centres are
disjoint](../../TDCSG/CriticalRadius/DisjointLimits.lean) on the two
positive tails. The common start may differ from the ray's initial
state. The proof does not identify the two limits with the continuations
of the common past constructed above.

### A patch preserved by translations

[Uniform synchronization passes to a recurrent
limit](../../TDCSG/CriticalRadius/PreferredLimits.lean) with the same
$\varepsilon$ and $M$. On this recurrent ray let
$K=\overline{\{a_i\mid c_i=c_0\}}$ and $D=K-K$.
[Chaining matching blocks](../../TDCSG/CriticalRadius/UniformSync.lean)
preserves the difference of the two starting centres. For any later
index $t$, a matching endpoint occurs between $t$ and $t+M$. Its
partner is at most one step from the initial physical label. These
short displacements have finitely many possibilities. Taking closures
gives a fixed finite $F$ with $K+z\subseteq K+F$ for every
$z\in D$ of norm below $\varepsilon$.

Applying the inclusion twice puts $x+z+w$ in $K+F+F$ for $x\in K$
and small $z,w\in D$. Near a fixed $x$, only the closed translates
containing $x$ can occur. Thus $z+w\in D$ for all sufficiently small
$z,w\in D$. Now look at a small part of $x+D$ near $x$. Choose a point
lying in as few of the translates $K+f$, $f\in F$, as possible. Nearby
points of that part lie in the same translates. Shifting one of these
translates back and using local addition in $D$ gives a
[patch of $K$ stable under small differences](../../TDCSG/CriticalRadius/SyncStability.lean).
Every translation between matching labelled blocks of length $M+1$
belongs to $D$, since these blocks contain the initial label.

### Paths and cosets

Fix a small such translation $z$. Recurrence and injectivity give
a bound, depending on $z$, on the gap between a matching endpoint
$u\in[t,t+M]$ and its partner $w$ for every sufficiently late $t$.
Here $a_w=a_u+z$ and $c_w=c_u$. Inside the stable patch, avoid the
finitely many boundary circle tests for the first $M$ steps. Follow
the ray from $t$ to $w$ in either direction as needed. Then traverse
the translated segment from $u$ back to $t$. The circle tests keep
this segment active. All intermediate offsets from $a_t$ belong to
a finite set depending on $z$. Closed disk constraints extend
[these paths](../../TDCSG/CriticalRadius/SyncLift.lean) to nearby
starts in $K$.

Choose [three small block translations](../../TDCSG/CriticalRadius/SyncGenerators.lean)
$v,w,d$ in a subgroup $H$ with a proper integer height. This means
there is an additive map $H\to\mathbb Z$ for which bounding both the
norm and the absolute height leaves finitely many elements. The third
translation belongs to the real span of the first two and has infinite
order modulo their integer span. From a fixed start $x$ in the smaller
patch, use these three translations and their negatives. All
intermediate centres stay in $x+F'+H$, where $F'$ combines the six
finite sets of path offsets. The [bounded steps
lemma](../../TDCSG/ForMathlib/BoundedSteps.lean) gives infinitely many
reachable endpoints within distance $|v|+|w|+|d|$ of $x$. The
[restricted graph therefore contains a ray](../../TDCSG/CriticalRadius/SyncReach.lean).
Its centres lie in finitely many cosets of $H$, which
[forces algebraicity](../../TDCSG/CriticalRadius/LineWalk.lean).

## Three disjoint arms in the limits of a preferred ray

If the critical radius is transcendental, the [limits of every
preferred critical ray contain a tripod](../../TDCSG/CriticalRadius/PreferredTripod.lean).
There is a two-sided path $x$ and a ray $y$ with $x_0=y_0$ such that
$x_t\ne y_k$ for every $t\in\mathbb Z$ and every $k>0$. Here the
vertices are labelled states. Every forward tail of $x$ and the ray
$y$ itself are limits of arbitrarily late shifts. This conclusion also
holds inside the limit set of any late-shift limit of the preferred
ray. As with preferred comparison, the allowed centres can be the
whole plane or finitely many parallel lines.

### A long shared prefix and a last meeting

Work on a recurrent limit. Fix a block length $L$. Two blocks match
if their labels agree and their centres differ by one translation at
all positions from $0$ through $L$. Suppose there is a bound $M$ such
that every pair matching by a sufficiently small translation can advance
by between $1$ and $M$ steps on each side to another matching pair with
the same translation. The two advances can differ. For one fixed $L$, this
[bounded synchronization forces algebraicity](../../TDCSG/CriticalRadius/BlockSync.lean).

Indeed, start with a pair matching through step $L+M+1$. Advance
until the first path reaches or passes a given visit to a regular patch.
The patch comparison supplies a partner for that visit on the second
path. Continue until the first path crosses the start of
a later copy of the original longer pair. Recurrence bounds the wait for
this copy, and the overshoot is at most $M$. At that position the
longer match specifies the partner on the second path by injectivity.
This bounds the lag at the patch visit for the chosen translation.
Applying this to three small translations gives the coset argument above.

Under transcendence, for each $N$ take a matching pair at distance
less than $1/(N+1)$ with no such advances bounded by $N$. A simultaneous
limit gives two rays agreeing through step $L$. Recurrence makes both
limits of arbitrarily late shifts. They have no common block of $L$
steps starting at positive indices on the two rays, even at different
indices. Such a block would lift to bounded advances on the approximating
pairs because displacements and labels on each fixed window eventually
agree exactly with their limits.

Only finitely many labelled states can be common to these rays. Each
ray has [finitely many centres on the boundary](../../TDCSG/CriticalRadius/SyncPatch.lean),
and each centre carries at most two labels. Infinitely many meetings
would give two meetings in the same order beyond all boundary visits
and more than $L$ steps apart on both rays. Preferred comparison would
identify the intervening blocks, giving the forbidden common block.

Take the last meeting **along the second ray**. Its index is at least
$L$ on each ray by their shared prefix and injectivity. The second ray
after this meeting misses the entire first ray. As $L$ grows, move
the origins to these meetings and [pass to a simultaneous
limit](../../TDCSG/CriticalRadius/TripodLimit.lean). The first path gains an
infinite past. At fixed signed lags, only finitely many relative
positions and labels are possible, so the disjointness persists.

### Three dense arms

[Reversing the past](../../TDCSG/CriticalRadius/TripodBranches.lean) now
gives three switch rays from the same root with pairwise disjoint
positive tails. At prime-power orders the positive tails are disjoint
even after forgetting the labels. For order seven the root lies in the
open active disk, since a boundary state in the labelled closure of an
infinite switch ray [admits at most two neighbours](../../TDCSG/CriticalRadius/SevenBoundaryBranches.lean).

On a recurrent limit, **each of the three arms has the same closure
of labelled states as that limit**, even after deleting any finite
prefix. The [forward tails](../../TDCSG/CriticalRadius/RayOrbitClosure.lean)
inherit visits with bounded gaps. To treat the
[reversed past](../../TDCSG/CriticalRadius/PreferredTripod.lean), shrink
any neighbourhood of a state in the closure to an open set whose
closure stays inside the neighbourhood. Every window of some fixed
length visits this smaller set on the recurrent ray. Visiting its
closure in that window is a finite union of closed conditions, so it
persists on every forward tail of $x$. End the window as far into the
past as desired.

## Separating two dense tails

For every critical switch ray and every direction $v$, a
[two-sided limit](../../TDCSG/CriticalRadius/SwitchBridge.lean)
$x_i=(b_i,d_i)$ has a boundary contact at zero with
$$
|p-b_0|=R,\qquad \operatorname{Re}(\overline{p-b_0}\,v)\ge 0.
$$
Its sufficiently distant negative and positive tails lie in distinct
components of the **strict** switch graph, which uses $|p-b|<R$.
Every forward tail of $x$ is a limit of arbitrarily late shifts of
the given ray. No preferred order is needed.

The [cut construction](strict-bridges.md) perturbs the phase along
$v$ and lowers the radius. Test whether the translated state is active
and its evaluation belongs to the initial orbit. In each symmetric
window about a maximizing cut, at least half the indices on the left
pass the test and at least half on the right fail it. A
[limiting window](../../TDCSG/CriticalRadius/CutWindow.lean) retains a
pair of opposite test results beyond each prescribed central block
along a subsequence. A [fixed strict path](../../TDCSG/CriticalRadius/CutPath.lean)
between those two limiting states would translate back to a path
forcing equal results. Beyond the finitely many boundary visits the
walk itself joins all states on each side. A path from one tail to
the other would therefore connect such a pair.

Even in the **closed** switch graph a finite deletion separates these
tails. Remove both labels at each boundary centre in the component of
$x_0$. Any surviving path from either tail stays in that component
and is therefore strict. The deleted centres differ from $b_0$ by
cyclotomic integers on a fixed circle, a
[finite set](../../TDCSG/CriticalRadius/OrbitSphere.lean). If $R$ is
transcendental there are **at most two** such centres, including $b_0$.
Three distinct ones would give a circle through three algebraic
points after translation and hence an
[algebraic radius](../../TDCSG/CriticalRadius/AlgebraicContacts.lean).

A single recurrent critical ray supplies these bridges in all
directions. As for the tripod, each tail has the full labelled
closure of that ray even after deleting an arbitrary finite prefix.
At a transcendental radius the opposite tails also evaluate into
[disjoint strict physical orbits](../../TDCSG/CriticalRadius/BridgeOrbit.lean).

### Detours on the original ray

At a transcendental critical radius, the bridge cut gives an
[obstruction on the original ray](../../TDCSG/CriticalRadius/BridgeBypass.lean).
The cut determines an integer $m>0$ and a set $F$ of at most two
offsets. With these fixed, choose any $B\ge 2m$, any finite set $G$
of allowed offsets and any $\varepsilon>0$. For arbitrarily late
$i$, the following hold.

* Each $z\in a_i+F$ satisfies $|p-z|>R-\varepsilon$. The ray hits
  $a_i+F$ at step $i+m$ and avoids it at $i$ and every $i+L$ with
  $2m\le L\le B$.
* For every such $L$, no path from $(a_i,c_i)$ to
  $(a_{i+L},c_{i+L})$ uses only centres in $a_i+(G\setminus F)$.

Take a bridge segment starting $m$ steps before the root on the
strict negative tail. Measure the deleted centres relative to this
start. A sufficiently close translated copy of the segment occurs
arbitrarily late on the original ray. Since $G$ is finite, any offset
in $G$ active at the copy is active at the limit. A permitted path
would therefore translate back to one avoiding the bridge cut.

This gives an algebraicity criterion. For each $m,F$, find a bound
$B$, a finite set $G$ and a tolerance $\varepsilon>0$ such that on
every sufficiently late block satisfying the first test, some landing
time $L$ in the stated range admits a path using $a_i+(G\setminus F)$.
The landing time may depend on $i$. The obstruction allows paths that
need offsets outside any fixed finite set as the starting index varies.

## Physical orbits in a minimal strict set

Suppose $R$ is transcendental. Fix any [minimal compact set $K$ for
strict moves](strict-regions.md), allowing empty interior.
[One recurrent ray](../../TDCSG/CriticalRadius/MinimalRay.lean) evaluating
in $K$ supplies both a tripod and bridges in every direction. On each
of the three tripod arms and each of the two tails of every bridge,
all sufficiently late evaluations share one infinite strict orbit with
closure **exactly $K$**.

To choose the phase $p$, take any point of $K$ whose full orbit avoids
both disk boundaries. Its full orbit equals its strict orbit and stays
inside $K$. Start a preferred ray at an active centre with initial
evaluation $p$. Every evaluation $c_i+(p-a_i)$ belongs to that orbit.
Evaluation is continuous, so a recurrent limit and every further limit
still evaluate inside the closed set $K$. Apply the tripod and bridge
constructions to this same recurrent ray.

Read the past of each two-sided limit in reverse. Each resulting ray
has only finitely many boundary visits. After those visits, consecutive
evaluations belong to a common orbit already at the smaller radius
$\max(|p-a_i|,|p-a_{i+1}|)$. They therefore share one strict orbit.
A physical evaluation determines the pulled-back centre once the label
is given. With only two labels, injectivity of the ray forces infinitely
many distinct evaluations. Minimality now gives the claimed closure.

The two tails of each bridge give **disjoint** strict orbits inside
one full orbit. Each contains a point of $K$ on a disk boundary because
the full orbit passes through the boundary contact and is the union
of the strict orbits of its boundary points. The tripod gives pairwise
disjoint positive tails of labelled states. Its three strict orbits
could coincide.

## Open questions

Can one choose a tripod and a finite set of labelled states so that
removing this set from the switch graph leaves the three tails in
distinct connected components? Disjoint arms alone allow other paths
to connect them arbitrarily far from the root.

The argument leaves open whether a transcendental critical radius can
occur. It gives no uniform synchronization bound for a general ray.
