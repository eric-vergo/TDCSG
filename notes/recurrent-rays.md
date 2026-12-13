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
