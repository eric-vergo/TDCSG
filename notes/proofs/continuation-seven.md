# Twelve strict exceptions at order seven

Eric Vergo and OpenAI GPT-6.3 Astra

Let $S=\sqrt{\sec^2(\pi/7)+16\sin^2(\pi/7)}$ and
$q=i\tan(\pi/7)$. Let $P$ be the union of the vertices of the two
regular heptagons centred at $-1$ and $1$ through $q$. The
[closed endpoint theorem](supercritical-seven-exact.md) gives density
for the full orbit of every point of the closed union at $S$.

The **strict orbit** consists of points attainable at some smaller
radius. Equivalently, every turn on the path starts strictly inside
the disk for that turn. The [comparison theorem](../../TDCSG/Continuation/Seven.lean)
`seven_closed_comparison` yields the following classification.

| Seed | Strict orbit at $S$ |
| --- | --- |
| In $P$ | Exactly the twelve points of $P$ |
| In the open union outside $P$ | Dense in the closed union |
| Outside the open union | The seed alone |

The first two cases imply that every sufficiently close, distinct
neighbour of a vertex has a dense strict orbit.

## Why precisely these vertices survive

At each order $n\ge5$, take $t=\sec(\pi/n)$ and $N_n$ the corresponding
polygon contact radius. The [two polygons](../../TDCSG/Supercritical/Necklace.lean)
through $i\tan(\pi/n)$ form a single finite orbit for every
$t\le r<N_n$. Every smaller orbit from the corner is contained in
the orbit at $t$. Taking the union over $r<N_n$ gives exactly $2n-2$
strictly reachable vertices, all in the open union. This is
`strictOrbit_necklacePoint`. At order seven the two heptagons share
the upper and lower corners, leaving twelve distinct vertices.

An open seed outside $P$ cannot reach $q$ strictly, since strict paths
can be reversed. The [strict reach lemma](../../TDCSG/Supercritical/SevenTriangle.lean)
therefore takes it to a seed $z$ of norm at most $43/100$ using a
radius strictly below $S$. That strict orbit closure contains the whole
central disk by [seven_core_strict_density](../../TDCSG/Supercritical/SevenExact.lean).

Inside the central disk choose a point whose strict and full orbits
coincide. Such points are [dense](../../TDCSG/Supercritical/CoreTransfer.lean)
by avoidance of countably many circles. The closure of the original
strict orbit contains every strict path from this point, since each
finite sequence of strictly interior turns persists under sufficiently
small perturbations. Its full orbit is dense, so the original strict
orbit is dense as well.
