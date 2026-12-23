# Compressing bounded transverse covers

Authors Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

For every order $n$, `smallDifferenceRadii n = boundedCosetRadii n`.
Both sets are precisely the radii $r$ that admit an injective switch walk in
finitely many translates of one subgroup with a proper integer height in the
plane. Injectivity refers to the pairs of pulled-back centres and disk labels.

The construction starts with an infinite-range normalized switch walk at
$n>0$ and radius $r$ with a finite coset cover, bounded auxiliary offsets,
and an integer height that is proper jointly with the physical and auxiliary
coordinates. It builds an injective walk at the same radius with the claimed
planar cover. It may choose a new phase and a new walk, and the new subgroup
can be nondense. With joint density and positive auxiliary dimension, the
original walk meets every coset of every planar proper-height subgroup in
only finitely many distinct centres.
[Lean compression](../../TDCSG/CriticalRadius/TransverseCompression.lean) ·
[Lean threshold equivalence](../../TDCSG/CriticalRadius/PrefixThresholdEquivalence.lean) ·
[Finite intersections](strip-persistence.md#finite-intersections-with-proper-height-cosets)

## A common set of sources

Let $H$ be the initial subgroup, $h$ its height, $w:H\to\mathbb R^k$ the
auxiliary homomorphism, and $B$ the bound on auxiliary offsets. The
infinite range forces $r>0$. Choose $t>0$ with $tB<r$ and work in
$E=\mathbb C\times\mathbb R^k$ with its maximum norm. A vertex $(b,z,c)$
uses a representative $b$, a subgroup offset $z$, and a disk label $c$.
Its lifted centre is $(b,0)+F(z)$ where $F(z)=(z,tw(z))$, and its height
is $h(z)$. Edges are given by the physical switch equation. Adding an offset
$g$ to each vertex translates the lifted centres by $F(g)$ and the heights
by $h(g)$, preserving the edges. The finitely
many switch displacements and representative differences give finitely many
offset increments. Thus the heights change by at most a fixed positive
integer $K$ across any edge. Joint properness still holds after scaling,
so only finitely many vertices have bounded lifted centres and bounded
absolute height. The walk is active at $p_0=(p,0)$ and visits infinitely
many vertices, so its absolute heights are unbounded. Choose the sign of
$h$ so that the starting vertex reaches arbitrarily high vertices.

By `exists_submodule_of_small_norm`, a real subspace $W\subseteq E$
contains every $F(z)$ with $\|F(z)\|<\delta$ for some $\delta>0$, and the
image of $F$ in $W$ is dense in $W$. Indeed, the spans of lifts below
positive norm cutoffs are nested and have nonnegative integer dimension.
Choose $\delta$ where that dimension is least. Every smaller positive
cutoff gives the same span, so $W$ has bases of arbitrarily short lifts.
Rounding the coordinates of any point of $W$ to integers in such a basis
approximates it by an image of $F$. The offset lifts of the original
walk form a bounded set because there are finitely many representatives.
For any $\eta>0$, cover those lifts by finitely many balls of radius
$\eta/2$. One ball contains offsets of unbounded positive height. Taking
differences with a fixed offset from that ball gives $g\in H$ with
$\|F(g)\|<\eta$ and arbitrarily large $h(g)$. Taking $\eta\le\delta$
places these differences in $W$.

At a phase $x$, a source for target $M\ge K$ is an active vertex of height
in $[0,K)$ from which an active path stays at nonnegative heights and
reaches height at least $M$. Stopping a path when it first crosses $M$
bounds its height by $M+K$. For nearby phases, activity in this height
range is confined to a common bounded ball. There are finitely many
vertices to test, and each inactive vertex at $x$ stays inactive on a
sufficiently small neighbourhood. Hence the source set can only shrink
under sufficiently small perturbations of $x$.

Each phase $x\in p_0+W$ has a source for each $M\ge K$. Approximate
$p_0-x$ by an offset lift in $W$, then add a tiny lift of large enough
positive height to get a translation of rise $m$ above the original
starting height. This keeps the translated phase $p_0-F(g)$ in the
neighbourhood of $x$ where sources can only shrink. Take an active path
from the original starting vertex to height at least $M+m$. The last
entrance across height $m$ is at height in $[m,m+K)$ and its tail stays
at heights at least $m$. Shifting this tail by $-g$ gives a source at
$p_0-F(g)$, which is also a source at $x$.

Choose a phase $q\in p_0+W$ and a target $L\ge K$ minimizing the number
of sources, and let $S$ be its nonempty finite source set. Nearby phases
have source sets contained in $S$ for target $L$. Increasing the target
can only remove sources. By the minimum, both operations preserve $S$
as long as the phase stays in some $W$-ball of radius $2\varepsilon>0$
about $q$. This proves the common-source property used below.
[Lean source stability and last entrance](../../TDCSG/CriticalRadius/Strip.lean) ·
[Lean finite source bridges](../../TDCSG/CriticalRadius/SourceBridges.lean)

## Paths for small shifts

Suppose $F(g)\in W$, $\|F(g)\|<\varepsilon$, and $h(g)\ge K$.
For any $Z\in W$ with $\|Z\|<\varepsilon$, the phases
$x=q-Z$ and $x-F(g)$ both have source set $S$. For each $u\in S$, take a
path from $u$ at $x$ to height at least $L+h(g)$. The bounded source
witness from `StripGraph.mem_sources_iff_exists_bounded_path` keeps
this path between heights zero and $L+h(g)+K$. Since the
source starts strictly below $h(g)$, the last entrance across that
height yields a prefix ending at the translate by $g$ of a source
$u'\in S$ at $x-F(g)$.

For any fixed finite list of shifts, all these paths use a finite pool
of lifted vertices. Their heights have a common bound and their lifted
centres have distance at most $r+\varepsilon$ from $q$. Joint properness
gives finiteness. Let $A'$ collect the centres of the pool, including the
sources, projected onto the plane. Project a prefix to the plane and
translate each centre by $z=Z.1$, retaining its disk label. Every state is active at $q.1$ and every edge satisfies the
switch equation because the centre differences are preserved. The path
starts at $z+\operatorname{center}(u)$ and ends at
$z+g+\operatorname{center}(u')$, using centres in $z+A'$. For any later
path, the same argument uses whichever small lift of the new cumulative
displacement is convenient.

## Choosing shifts with a proper planar height

Set $\eta=\min(\delta,\varepsilon/6)$. Consider offsets of height at
least $K$ and lifted norm less than $\eta/4$. If two of their physical
projections are nonparallel, choose such offsets $v,w$ and let
$V=-2v$, $W_0=-2w$. Choose an offset $u$ with an even smaller lift
and $h(u)\ge h(v)+h(w)+K$. Set $d=-v-w+u$. Its height is at
least $K$ and its lift has norm less than $\eta$.
The coefficients of $d$ in the basis $V,W_0$ lie in $(1/4,3/4)$ for
small enough $u$, by continuity of the linear coordinate functions
at $-v-w$. For $k>0$, any equality $kd=iV+jW_0$ with integers $i,j$
would force $i,j>0$. Applying $h$ would equate a positive height with a
negative one.

If all those physical projections are collinear, fix one nonzero $v$
among them, set $V=-2v$, and take $W_0=0$. Choose $u$ with a sufficiently
small lift and $h(u)\ge h(v)+K$ from the same family.
Then $d=-v+u$ has a coefficient in $(1/4,3/4)$ along $V$, height at
least $K$, and lift of norm less than $\eta$. Again $kd=iV$ with $k>0$
would force $i>0$ and contradict the signs of the heights. To construct
the new subgroup, take the nonparallel second side $IV$. An integer
relation between $kd$, $V$, and $IV$ has zero coefficient on $IV$
because $d$ and $V$ lie on the real line of $v$.

In both cases, write $W_*$ for the nonparallel second side used for the
subgroup. Let $H'$ be the integer span of $V,W_*,d$. Each element has
unique integer coefficients $(i,j,k)$ because no positive multiple of
$d$ lies in the integer span of $V,W_*$ and the sides are linearly
independent. Define its new height to be $k$. Bounding the height and
the physical norm bounds $iV+jW_*$ after subtracting $kd$. The two
linear coordinate maps then bound $i$ and $j$, which proves properness.
The shifts $-V,-W_0,d$ lie in $H'$. Each nonzero shift on this list has
a small lift in $W$ and height at least $K$ in the original subgroup.
The zero shift can use a trivial path.
[Lean shift selection](../../TDCSG/CriticalRadius/ShortHeightTile.lean) ·
[Lean proper height](../../TDCSG/CriticalRadius/FrameTileConverse.lean)

## Building an infinite walk in the plane

Fix one source in $S$ as the start. Work in the normalized switch graph
at phase $q.1$ and radius $r$, restricted to centres in $H'+A'$. Let
$P\subseteq H'$ contain the displacements $z$ for which a state at
$z+\operatorname{center}(u)$ with the label of some $u\in S$ is
reachable from the start. This set contains zero.

If $z=aV+bW_0$ belongs to $P$ with $a,b\in[0,2]$, take
$Z=aF(V)+bF(W_0)\in W$. The bound on the two side lifts gives
$\|Z\|<\varepsilon$. Use the projected paths to show that
$z-V$, $z-W_0$, and $z+d$ belong to $P$. The coefficient lemma asks
for these closures at $[0,2]^2$ and shows $P$ is infinite. In the
iteration, add $d$ at coefficients in $[0,1]^2$, then subtract a side
if its coefficient exceeds one. This represents every nonnegative
multiple of $d$ modulo the integer span of the sides by an element
of $P$. Distinct multiples have distinct representatives.

Because $S$ is finite, any finite set of reachable states could witness
only finitely many displacements in $P$. There are therefore infinitely
many reachable states. The graph is finitely branching since there are
two labels and the exponent of a switch can be reduced modulo $n$.
Apply `SwitchWalk.exists_injective_walk` to obtain an injective walk
in the restricted graph. Its range of pulled-back centres is infinite,
each pulled-back centre belongs to $H'+A'$, and every state is active
at the original radius $r$.
[Lean parallelogram iteration](../../TDCSG/CriticalRadius/FrameTile.lean) ·
[Lean compression](../../TDCSG/CriticalRadius/TransverseCompression.lean)

## Equality of the radius sets

A small difference witness gives the initial bounded transverse walk by
prefix compactness and the height projection theorem. Compression gives
an exact-radius walk with a fixed planar cover, whose finite prefixes
witness membership in `boundedCosetRadii n`. In the other direction, a
bounded coset witness gives an infinite-range walk with the fixed planar
cover by prefix compactness. One can extract an injective walk on its
visited states and keep the cover. The small difference counting converse
applies with zero auxiliary dimension.
[Small difference prefixes](small-differences.md) ·
[Bounded coset compactness](coset-threshold.md#why-the-cover-survives-passage-to-an-infinite-walk)

At $n=0$ the switch factor is $1$, so $a_i-c_i$ is constant along any
prefix. A prefix through vertex two has three states and only two disk
labels. Two states must share a label and hence have equal centres.
Such a prefix cannot be injective, so both radius sets are empty.

For orders with infinite groups at some radius, both radius sets have
infimum $r_c(n)$. If either contains $r_c(n)$, that radius is algebraic
over $\mathbb Q$. For $n>2$ its degree is then at most twice the degree
of the rotation field. Endpoint membership at the unresolved orders
remains open.
[Lean equivalence and degree bound](../../TDCSG/CriticalRadius/PrefixThresholdEquivalence.lean)
