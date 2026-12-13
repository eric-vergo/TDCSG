# Two ends and escape rates from positive-area returns

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Written proof outside Lean. Assume the [open part](planar-forest.md)
$P$ of a hypothetical transcendental critical radius, with strict switch
edges, connected patches $P_i$, offsets $a_i$ and return group $H$ of rank
$d\ge4$. The corrected displacement from $x\in P_i$ to $y\in P_j$ in the
same component is
$$
v_{xy}=y-x+a_i-a_j\in H.
$$
We use positions in this formula and keep the layers in the graph. Write
$p:H_{\mathbb R}\to\mathbb R^2$ for physical projection, where
$H_{\mathbb R}=H\otimes\mathbb R$ uses lattice coordinates.

Suppose there is a positive-area Borel set $A$ in one patch and a rational
subspace $V\subset H_{\mathbb R}$ such that

* all strict returns between points of $A$ have displacement in $J=H\cap V$,
* $\dim V=b+1$, $\dim p(V)=b$, where $b=1$ or $2$.

These hypotheses follow from the [common positive densities](critical-drift.md#which-heights-can-have-common-positive-densities)
for $d-3$ independent heights in addition to the physical coordinates.
The results below concern the entire strict saturation $S$ of $A$.

**Theorem.** There is an integer height $g$ on $H$ and a vector
$w\in V\cap\ker p$ with $g(w)=1$ such that for area-almost every
$x\in S$, the following hold for its strict component $C$.

1. Each bounded interval of $g(v_{xy})$ contains only finitely many
   vertices $y\in C$. The component has exactly two ends, one in each
   direction of this height. Levels occupied by $C\cap A$ have positive
   asymptotic frequency, the same in both directions.
2. There is $0<\ell_C<\infty$ such that, uniformly over $y\in C$ as
   $|k|\to\infty$, writing $k=g(v_{xy})$,
   $$
   v_{xy}=kw+o(|k|),\qquad
   d_C(x,y)=\ell_C|k|+o(|k|). \tag{1}
   $$
   Here $d_C$ is shortest path length and the vector estimate uses any
   norm in lattice coordinates. Every geodesic ray from $x$ thus has
   limiting average displacement $w/\ell_C$ or $-w/\ell_C$, with both
   signs realized. Every simple ray escapes in one of the two directions,
   but (1) does not assert a speed in its own step count if it backtracks.
3. For any fixed finite list of heights $h$ with integrable conformal
   densities positive almost everywhere on $A$,
   $$
   h(v_{xy})-\log |k|\longrightarrow-\infty \tag{2}
   $$
   uniformly in the same limit. This is one-sided for each listed height.

Thus the return restriction yields sublinear control between visits, even
on branches off the geodesics. On the other hand the distance of $v_{xy}$
from $V$ is **unbounded on every simple ray** under transcendence. A bound
would leave finitely many cosets of $J$, which has a proper height, and
[strip persistence](strip-persistence.md) would give algebraicity.

## Counting all vertices at a level

Take a basis of $J$ with the first $b$ vectors projecting to a real basis
of $p(V)$. Since $J$ is saturated in $H$, extend it to a basis of $H$.
Write $H=J\oplus D$ in this basis and let $g$ select the last coordinate
of $J$, zero on $D$. Write $u$ for the corresponding basis vector. Then
$(p,g)$ is injective on $V$ and the specified $w$ exists uniquely. In
particular $g$ is proper on $J$ jointly with physical norm. Let $B\ge1$
be an integer bounding the absolute change in $g$ on a corrected edge.
There are only finitely many corrected edge increments.

For $x\in S$ define $r(x)\in D$ to be the $D$-coordinate of $v_{zx}$ for
any $z\in A$ in its component. The return hypothesis makes this independent
of $z$. Both $S$ and this function are Borel by enumeration of strict words
and translation on their open domains. In particular
$$
r(y)-r(x)=\operatorname{pr}_D(v_{xy}).
$$
Set
$$
 L=p(J\cap\ker g),\qquad T=\mathbb R^2/L,\qquad \theta=p(u)\pmod L,
 \qquad \tau(x)=x-a_i-p(r(x))\pmod L\quad(x\in P_i).
$$
This is a torus for $b=2$ and a cylinder for $b=1$, with ordinary quotient
area $dt$. Addition of $\theta$ has no period, since $p$ is injective on
$H$. We have
$$
 \tau(y)=\tau(x)+g(v_{xy})\theta.
$$
For $S_t=\tau^{-1}(t)$ and every nonnegative Borel $f$,
$$
 \int_T\sum_{y\in S_t} f(y)\,dt=\int_S f(y)\,dy. \tag{3}
$$
Indeed, partition by patch, value of $r$ and translate of a half-open
fundamental region in the quotient formula. Each piece maps injectively
by translation. In particular $n(t)=|S_t|$ is integrable, and all fibers
$S_{t+k\theta}$ are finite for almost every $t$ simultaneously over
$k\in\mathbb Z$.

Use the graph $G_t$ on these fibers, calling $k$ the level of $S_{t+k\theta}$.
The fibers are disjoint and their union is saturated by the strict graph.
Moving $t$ to $t+\theta$ decreases all levels by one without changing the
underlying graph. All tests of connectivity, even within a set of levels,
are measurable by enumeration of finite paths, using the countable
partition in (3) to enumerate the vertices. Null exceptions in $t$ discard
only an area-null set in $S$ by (3).

Almost every component in $S$ is unbounded in both height directions.
Indeed on components bounded below, choose one vertex at minimum height,
breaking finite ties by a fixed Borel order. Finiteness at each level holds
off a saturated null set by (3). The choice is measurable by strict path
enumeration and independent of the root. Each vertex sends one unit to the
chosen vertex. The integrals sent and received agree by partitioning the
transport by the first witnessing word and using translation invariance of
area. Since each component is infinite, every chosen vertex receives
infinite mass. They form a null set and so does their saturation. Reverse
$g$ for the other direction. Using (3) and discarding countably many shifts
of a null set, this holds for **every** component of $G_t$ at almost every
$t$.

## The two ends

Every component crosses the levels $[0,B)$, so the number of components is
at most $\sum_{k=0}^{B-1}n(t+k\theta)$, an integrable function. For an
integer $j$ let $N_j(t)$ count the infinite components after restricting
$G_t$ to levels at least $j$. Each has a vertex in $[j,j+B)$, by following
a path in the full graph down below $j$. Thus $N_j$ is integrable too.
Deleting the finite level $j$ leaves at least one infinite component in
each previous infinite component by local finiteness. Hence $N_{j+1}\ge N_j$.
Their integrals agree by translation, even on the cylinder. So almost
everywhere the counts agree for all $j$.

Two infinite components above a cut in the same full component would join
at some lower cut, using any finite joining path. This contradicts equality
of the counts, since every infinite component at the lower cut has an
infinite descendant at the upper cut. Conversely every full component has
an infinite piece above each cut, since it is unbounded above and deleting
the finite strip $[j-B,j)$ can split it into only finitely many pieces.
The same proof works below. Each simple ray must tend to one sign of
infinity because every bounded strip is finite and jumps are bounded.
Rays tending to the same sign have tails in the same component after
removing any finite set, by taking a cut beyond it. Opposite signs are
separated by a finite strip. Infinite pieces on both sides contain rays
by finite branching. This proves the assertion on ends.

## Short connections at recurrent levels

For a positive integer $M$ call $j$ good if at the levels $[j,j+B)$
all vertices have $\|r\|\le M$ and any two in the same full component
are at graph distance at most $M$. The paths measuring this distance
can use all levels. The condition at zero holds eventually as $M$ grows,
since the strip is finite. At almost every $t$ with a nonempty graph,
some $M$ gives good levels of positive asymptotic frequency $\rho$ in
both directions, with the same frequency on both sides. Also the averages
of $n(t+k\theta)$ converge to a common finite value in both directions.
These facts follow by the pointwise ergodic theorem applied to $n$ and
the countably many good-level indicators. For the cylinder use invariant
bands of finite measure in the coordinate perpendicular to $p(V)$, since
$\theta$ lies along $p(V)$. On each finite-measure space the limiting
averages are conditional expectations on the invariant sets, so those
for the increasing indicators tend to one almost everywhere.

In particular, for $|k|\to\infty$, good levels immediately to either side
of $k$, even with a fixed buffer $B$, differ from $k$ by $o(|k|)$. Otherwise
a gap of fixed relative size contradicts the positive frequency by
subtracting prefix counts. Between such levels, including their strips,
the total number of vertices is $o(|k|)$ by the same subtraction for $n$.
Fix one anchor in each component at each good strip, chosen by a fixed
Borel order. Every vertex at level $k$ can reach the anchor in its
component at either neighboring good strip within $o(|k|)$ steps. Indeed,
follow a simple path toward one strip until first hitting either strip.
This initial segment stays between the strips and is bounded by their
intervening count. The two anchors can also be joined within that count
plus $2M$, by taking the portion of a connecting path between its last
visit to the lower strip before its first visit to the upper strip and
that first visit, and using the good-strip bounds at the ends. Here the
buffer can be chosen to keep the strips disjoint and $k$ between them.

Since $r$ changes by bounded amounts on edges, this proves
$\|r(y)\|=o(|k|)$ uniformly at level $k$. For a root at level zero, subtract
$kw$ and $r(y)-r(x)$ from $v_{xy}$. The result belongs to $V\cap\ker g$.
Its physical projection is $o(|k|)$ by boundedness of $P$ and the finite
patch offsets. Since $p$ is injective on this subspace, the vector estimate
in (1) follows.

## A common distance rate in both directions

For the distance calculation use the space of pairs $(t,C)$ with $C$ a
component of $G_t$, counting components over $dt$. This is a finite measure
by the strip bound. One can enumerate the components by their first
vertices in the zero strip. The transformation $U(t,C)=(t+\theta,C)$
preserves this measure since it reindexes the very same components. All
almost-everywhere statements here therefore hold for all components at
almost every $t$.

Apply the pointwise ergodic theorem on this space to the indicator of
$C\cap S_t\cap A\ne\varnothing$. The common forward and backward frequency
is strictly positive almost everywhere. Its zero set is invariant, and
the indicator integrates to zero there. Yet every component meets $A$,
so the countably many shifts of the indicated event cover the pair space.
This proves the frequency claim. In particular any gap between consecutive
occupied levels is sublinear in the distance of the gap from level zero.

For distances, work separately for each fixed $M$ and on the invariant
set where the good frequency is positive.

Index the good levels in increasing order as $(j_i)_{i\in\mathbb Z}$ with
$j_0$ the first nonnegative one. For a component $C$ let $a(i)$ be its
anchor at $j_i$, using the same order after any shift of the levels.
For an integer $p'\ge B$ define $F_{p'}(t,C)$ as zero when level zero is
not good, and otherwise as the distance from its anchor to the anchor
$p'$ good levels later. This function is integrable. In fact the distance
is bounded by $2M$ plus the number of vertices **in this component** from
the first level through the end of the last strip, by the connecting
path argument. Summing this bound over components at a good starting
level counts each such vertex once. On integrating in $t$, each vertex
level is charged by at most $p'+B$ good starting levels. To see this,
translate each term counting level $k\ge0$ by $k\theta$ so the counted
level becomes zero. Its starting level must be good, at most zero, and
its $p'$-th successor must be at least $1-B$. There are at most $p'$
such starts below $1-B$ and at most $B$ others. The integral is thus
bounded by $2M$ times the volume of the pair space plus
$(p'+B)\int_T n(t)\,dt$.

Write $A_{p'}$ for the common forward and backward ergodic average of
$F_{p'}$ under $U$. Since $j_i/i\to1/\rho$ in either direction,
$$
 \frac1l\sum_{i=0}^{l-1}d_C(a(i),a(i+p'))\longrightarrow A_{p'}/\rho
$$
as $l\to\infty$, and the same holds summing over $-l\le i<0$.
This just sums the observable over all integer levels in the corresponding
range, including the zeros at nongood levels.

Group the forward sum by $i$ modulo $p'$. In each group the successive
strips are disjoint and ordered, since $p'\ge B$. The sum of distances
along that chain of anchors is at least the distance between its first
and last anchors, and exceeds it by at most $2M$ per intermediate anchor.
Indeed a shortest path between the extreme anchors crosses the intermediate
strips in order on first entrance, within distance $M$ of their anchors.
For fixed $p'$ the extreme distance differs from $d_C(a(0),a(l))$ by
$o(l)$. The starting indices differ by a bounded amount and the terminal
indices by at most $p'$. Any fixed number of consecutive strips there
spans $o(l)$ vertices by the prefix count argument above, so the anchors
are $o(l)$ apart, also for overlapping strips by enclosing them between
two further disjoint good strips. The same estimates hold for the backward
sum with extreme indices $-l,0$. Consequently both sequences
$$
 \frac{d_C(a(0),a(\pm l))}{l}
$$
have all lower and upper limits in the same interval
$[A_{p'}/(p'\rho)-2M/p',\ A_{p'}/(p'\rho)]$ for every $p'\ge B$.
They converge to a common finite value. Conversion to integer levels gives
a common rate $\ell_C$ per absolute level, at least $1/B$ by the step bound.
The neighboring-anchor estimate extends it to all vertices, proving (1).
Changing the root in the component only adds bounded errors.

To realize both signs by geodesics from $x$, take shortest paths to
vertices tending to positive infinity and pass to a diagonal limit.
The last visit of any such path to a fixed strip about level zero occurs
at uniformly bounded path distance from $x$, since the strip is finite
and every prefix is shortest. Use a strip wide enough to separate the
two signs. Thus the limiting ray escapes positively. Reverse signs for
the other ray. Substituting $d_C(x,y)=j$ at step $j$ in (1) proves the
average displacement assertion.

## One-sided bounds from the densities

Let $f$ be one of the listed area densities, extended along the saturation
by its given conformal identities. Discard the saturation of the null
exceptions to these identities and finiteness. Then $0<f<\infty$ almost
everywhere on $S$. By (3), $Q(t)=\sum_{y\in S_t} f(y)$ is integrable.
For every $\varepsilon>0$,
$$
 \sum_{k\ne0} |\{t:Q(t+k\theta)>\varepsilon|k|\}|
 \le 2\varepsilon^{-1}\int_T Q(t)\,dt.
$$
This follows by translation and counting the possible $|k|$ pointwise.
Hence $Q(t+k\theta)=o(|k|)$ almost everywhere by summability, taking
countably many $\varepsilon$ decreasing to zero. For $x$ at level zero,
$f(x)\exp h(v_{xy})=f(y)\le Q(t+k\theta)$, proving (2).

The argument for (2) needs separate positive densities to apply it to
the negatives of the listed heights. The sublinear estimate in (1) allows unbounded deviations
from the line $\mathbb R w$ and does not give a strip of fixed width.
No general existence of the positive-area return set $A$ is proved here.
