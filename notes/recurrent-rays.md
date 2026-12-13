# Recurrent switch rays and branching

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Fix $n>0$ and an injective switch ray $(a_i,c_i)$ at phase $p$ and
radius $r$. Here $a_i$ is a pulled-back centre, $c_i$ is a physical
label and $p-a_i$ is the offset.

## Recurrent limits

[Every ray has a uniformly recurrent limit](../TDCSG/CriticalRadius/RecurrentRay.lean)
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
[one-sided displacement sequence determines the offset](../TDCSG/CriticalRadius/RayItinerary.lean).
For every $\varepsilon>0$ a common initial block of $L=L(n,\varepsilon)$
steps forces starting offsets to be less than $\varepsilon$ apart.
The comparison block only needs to be active at radius $R$.

Translate the comparison block so that its pulled-back centres coincide
with those of the first block. If the phases are at least $\varepsilon$
apart, the [midpoint estimate](../TDCSG/Family/Separation.lean) keeps
the whole block active at radius $\sqrt{R^2-\varepsilon^2/4}$.
For $0<\varepsilon\le 2R$ this contradicts the
[uniform subcritical bound](../TDCSG/CriticalRadius/MandatoryDetours.lean)
once the block is long enough. Larger separations are impossible even
at the first centre.

## A common infinite past

[Two bi-infinite walks in the limit set](../TDCSG/CriticalRadius/RayFork.lean)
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
[preferred ray](../TDCSG/CriticalRadius/PreferredSwitch.lean). Every segment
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
[identical labelled blocks](../TDCSG/CriticalRadius/RayRejoin.lean).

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
midpoint synchronization](../TDCSG/CriticalRadius/RaySync.lean). Two
blocks synchronize when they end with the same displacement and label
and one stays active at the smaller midpoint radius. If nearby starts
always synchronized this way, their fixed separation would allow the
blocks to be chained into a walk at that smaller radius.

Passing to simultaneous limits gives two distinct first steps from a
common state. At any labelled rejoin, [each branch contains a boundary
centre absent from the other](../TDCSG/CriticalRadius/RayResynchronization.lean).
A boundary centre shared by the branches stays active at the midpoint
radius of the nearby starts because both approximating centres occur on
the original ray. Strict interior centres stay active by continuity.

The [bounded synchronization
alternative](../TDCSG/CriticalRadius/SyncLimits.lean) ignores activity at
the midpoint radius. Either all sufficiently close late starts
synchronize in bounded length or two limits from a common state have
disjoint positive tails. In a preferred ray's limit, a [regular open
patch](../TDCSG/CriticalRadius/SyncPatch.lean) is available for any such
length bound. The patch avoids the finitely many circle tests for all
short displacements. Aligned blocks passing through the patch can be
translated to each other's starts while remaining strictly active and
within the restriction. Preferred comparison then makes the aligned
blocks agree.

On a recurrent critical ray, [uniform synchronization together with a
regular patch forces algebraicity](../TDCSG/CriticalRadius/SyncCosets.lean).
Each small same-label displacement can then be realized by a bounded
change of index at visits to that patch. The coset argument uses these
realizations to obtain algebraicity. Hence [every preferred
critical ray and every late-shift limit of one has disjoint limiting
positive tails](../TDCSG/CriticalRadius/PreferredLimits.lean) if the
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
radius](../TDCSG/CriticalRadius/ParallelRejoin.lean). If the common
starting centre is on the boundary, opposite approach sides would
place it strictly inside the disk, so there is at most one history.

## A possible extension to arbitrary rays

For a recurrent ray with uniform bounded synchronization, let $K$ be the
closure of the centres with one physical label and set $D=K-K$.
Chaining synchronized blocks could show that each small
$\delta\in D$ is transported to within a bounded number of steps of
every sufficiently late centre. The other label is accessible by a
step from a finite alphabet. Thus one can look for a fixed finite set
$F$ with $K+\delta\subset K+F$ for all small $\delta\in D$.

Partitioning $K$ into small cells would express every difference as a
fixed translation plus two small differences. This would put $K+D$
and $D+D$ inside finite unions of translates of $K$. Near zero, only
translates containing zero can contribute, and each is contained in
$D$. This would give local closure of $D$ under addition. A relative
open patch of $D$ inside one of the finitely many translates of $K$
could then provide a patch of $K$ stable under small $D$-translations.
The remaining step is to use reversed translated prefixes to realize
short jumps there and apply the bounded-lag argument.
