# The sharp threshold for bounded turns per edge

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $R=\sqrt{3+\varphi}$, where $\varphi=(1+\sqrt5)/2$. Consider either
one-sided Penrose vertex set with the unit edges in the five pentagrid
directions, or the square grid on $\mathbb N^2$. Assign a point of the
complex plane to each vertex. Require that from the point assigned to
one end of each edge we can reach the point at the other end in at most
$B$ actual turns of the two disks of radius $r$. The word of turns may
depend on the individual edge.

**An injective assignment for some finite $B$ exists exactly when
$r>R$.** The threshold remains the same if up to $J$ vertices may share
a point, for any fixed positive integer $J$. These are the four
equivalences in [PortalPenrose](../../TDCSG/Walls/PortalPenrose.lean).

The critical case is especially informative. Some orbits are infinite
at $R$. Even so, for fixed $B,J$ there is a patch size beyond which
local assignments necessarily exceed the allowed multiplicity. The
result holds in every patch of that size, independently of its location
or the chosen side.

## Using the sharp covering radius

The [covering theorem](../../TDCSG/Walls/RhombRadius.lean) says that
every point of the plane is within $\varphi-1<1$ of a Penrose vertex.
For an arbitrary centre $c$ and grid index $(i,j)$, choose such a
vertex $g(i,j)$ near

$$
c + 2(i+\mathrm i j).
$$

Two distinct sites are at least two units apart, so they cannot choose
the same vertex. For grid neighbours the two chosen vertices are less
than four units apart. If $m$ is their shortest Penrose walk length
and $d$ their Euclidean distance, the
[distance bound](../../TDCSG/Walls/StarCodePath.lean) gives

$$
m^2\le 2d^2+81\le 113<11^2.
$$

Thus ten unit edges suffice. No disjointness of the connecting walks
is needed. [PortalPenroseGrid](../../TDCSG/Walls/PortalPenroseGrid.lean)
concatenates the actual words along the walks. A Penrose assignment
with bound $B$ induces a square-grid assignment with bound $10B$.
Sampling without repetition preserves the multiplicity bound.

## An obstruction in every sufficiently large ball

Take the square size $N$ from the
[finite grid obstruction](../../TDCSG/Walls/PortalGridObstruction.lean)
at budgets $10B,J$. It is uniform over all disk radii $r\le R$.
The [counting estimates](walls-portal-count.md) allow this size to be
chosen before the starting point of the assignment is known.

Every sampled vertex for $0\le i,j<N$ lies within $4N+1$ of $c$.
A connecting walk of length at most ten stays within $D=4N+11$.
Consequently only Penrose edges with both ends in the closed ball
of radius $D$ about $c$ are needed. The ball meets the vertex set
in a finite set by local agreement with a generic pentagrid.
[PortalPenrosePatch](../../TDCSG/Walls/PortalPenrosePatch.lean)
proves that any assignment satisfying the edge bound just there
identifies at least $J+1$ of those vertices. This also covers zero
edge budget and zero allowed multiplicity.

## Above the threshold

For $r>R$ use the [deflated internal coordinates](walls-star-code.md).
The resulting code is injective on each side. Its upper word bound is
a fixed constant times the ceiling of physical distance, so every unit
edge has a common finite budget. The sampled grid gives one injection
of the whole quadrant with the same bound on every finite square after
multiplication by ten. No smaller test radius is required in the
threshold statements.
