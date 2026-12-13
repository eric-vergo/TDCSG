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

## Future direction outside Lean

Choose a fixed order on the finite alphabet of labelled displacements.
In an infinite, locally finite component of the switch graph, try choosing
a ray whose every finite subpath is lexicographically first among the
shortest paths with those endpoints. One way to construct it is to take
limits of preferred paths from a fixed root to vertices going to infinity.

Suppose two branches of a limiting fork first rejoin at a common state.
Prefer the shorter connecting path, breaking ties by the fixed order.
If all its intermediate states are strictly active, a sufficiently small
translation keeps them active. Approximate the other path by a translated
block of the original ray. Its endpoints are also the endpoints of the
translated preferred path. Replacing the block would contradict the
choice of ray. Thus the preferred path should have a boundary contact
strictly between the fork and the first rejoining.

Can recurrent trees of continuations, or many such forks, force enough
relations among boundary contacts to prove algebraicity of the critical
radius?
