# Encoding an infinite Penrose graph in one disk orbit

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $\zeta$ be the primitive fifth root used for the five directions,
$E=\zeta-\zeta^2$, $\varphi=(1+\sqrt5)/2$ and $\tau=\varphi-1$.
An integer label $a\in\mathbb Z^5$ has weight $\sum_j a_j$, physical
projection $P(a)=\sum_j a_j\zeta^j$ and internal projection
$I(a)=\sum_j a_j\zeta^{2j}$. For either one-sided Penrose vertex set,
join two vertices when their difference is $\pm\zeta^j$.

**The threshold with common strict slack is $R=\sqrt{3+\varphi}$.**
For every $r>R$, one can encode all vertices in a single orbit at some
$s<r$. One fixed disk word per directed edge direction works across the
whole graph. Conversely, even an injection into a single orbit at some
$s<r$ requires $r>R$. The words and the encoding need only be chosen
once for both one-sided sets.

## Why the internal coordinate retains every vertex

[StarCode](../../TDCSG/Walls/StarCode.lean) proves that $P$ and $I$
have the same kernel, the constant labels. Indeed, if $P(a)=0$ then
$5a$ has the same weight and physical projection as the constant vector
with entries $\sum_j a_j$. Uniqueness at fixed weight gives equality.
Permuting the directions by doubling modulo five takes $P$ to $I$
and preserves constant vectors. Thus $I$ determines $P$ and conversely.
Among weights 1 through 4 even the label itself is unique.

The four pentagonal windows have circumradii at most $\varphi$. A
one-sided vertex lies in a shifted window with shift of norm at most
one, so $\|I(a)\|\le 3$ suffices. Adding the constant vector of ones
converts weights $-2,-1$ into $3,4$ without changing either projection.

## A fixed disk word for every occurrence of a direction

[StarCodeCloud](../../TDCSG/Walls/StarCodeCloud.lean) uses the encoding

$$
C_n(P(a))=-E+c_n I(a),\qquad c_n=2E\tau^n.
$$

Given $r>R$, choose $\rho>0$ with $4\rho<r-R$. The
[local translation theorem](../../TDCSG/Physics/Cloud.lean) supplies
$s<r$ such that each translation in $2E\mathbb Z[\zeta]$ of norm at
most $2\rho$ has a single word valid at radius $s$ throughout the
closed ball of radius $2\rho$ about $-E$.

Choose $n$ large enough that $6\|c_n\|\le\rho$. Since
$\tau=\zeta+\zeta^4$, the translation $c_n d$ is in the module for
each $d\in\mathbb Z[\zeta]$. For $\|d\|\le6$ it has the required
size. Every source $C_n(P(a))+u$ with $\|u\|\le\rho$ lies in the
common ball. Taking $d=I(a)$ puts each code in the orbit of $-E+u$
for the same offset $u$. Taking $d=I(b)-I(a)$ realizes any directed
difference. In particular the ten choices $d=\pm\zeta^{2j}$ give
ten words for all edges. Validity persists at every larger radius.
The finite maximum of their lengths bounds the number of disk turns
per edge.

For an explicit example, `starCloudWords_eleven_fifths` proves that
$r=11/5$, $n=16$ and $\rho=1/100$ suffice. Here
$R<11/5<S=2\sqrt{4-\sqrt5}$. The finite necklace orbit still exists,
while another orbit carries the entire graph.

Conversely the vertex set is infinite by relative density. If it injects
into an orbit at radius $s$, the disk group there is infinite and
$R\le s$. This proves the sharp statements
`penrose_orbit_embedding_iff` and `starCloudWords_iff`. The converse
uses the common smaller radius. The [critical walk argument](walls-star-walk.md)
separately rules out uniformly bounded edge words for these affine
encodings even with closed tests exactly at $R$.

## Encoding near zero

At $r\ge S$ the encoding $P(a)\mapsto c_{16}I(a)$ also works, in the
orbit of zero. Its norm is at most $1/100$. The
[edge construction](../../TDCSG/Walls/StarCodeEdges.lean) covers the
whole closed ball of radius $1/50$ about zero for every signed direction.
Both endpoints lie within $1/20$ of zero, away from the exceptional
necklace sites. The strict endpoint theorem gives a word at each source
whose tests hold with slack. Its maximum required radius is continuous
in the source. A finite subcover and a maximum over the ten directions
give one finite menu and one radius strictly below $S$. Here the choice
within the menu may depend on the source.

## Which internal starts actually occur?

[StarCodeLens](../../TDCSG/Walls/StarCodeLens.lean) proves density of
the internal starts for a step $d=\zeta^{2j}$ throughout the open lens

$$
\|x\|<5/4,\qquad \|x+d\|<5/4.
$$

Indeed the physical projection of the weight-zero layer is relatively
dense and admits arbitrarily small golden contractions within itself.
It is therefore dense. Doubling the indices and shifting by one label
give internal density at every integral weight. Both middle pentagons
have inradius $\varphi^2/2>5/4$, so small enough displacements in either
one-sided limit retain every weight-two start in the lens and its
weight-three endpoint.

## How far apart are the codes in disk turns?

The [metric proof](../../TDCSG/Walls/StarCodeMetric.lean) gives a single
constant $B$ at a fixed deflation and shared test radius. At every larger
radius, the minimum actual word length $m$ between codes of two vertices
$x,y$ on the same side satisfies

$$
2\varphi^n\|x-y\|\le m\le B\lceil\|x-y\|\rceil.
$$

The [lower bound](walls-star-lower.md) applies even to words with idle
letters. For the upper bound, first consider pairs within distance three.
Their lift differences have weights between $-3$ and $3$, physical norm
at most three and internal norm at most six. The bounded window theorem
gives finitely many such differences. Choose a common translation word
for each and let $B$ bound their lengths.

If the distance is greater than three, move two units along the segment
toward the target and choose a vertex within one unit of that point,
using the [covering theorem](../../TDCSG/Walls/RhombHole.lean). The
chosen vertex is at most three units from the source and reduces the
distance remaining by at least one. Induction gives the stated upper
bound. The same concatenated word works throughout the offset ball.
The metric comparison concerns the encoded subset of the orbit.

## Exact length of a shortest walk on the vertex graph

[StarCodePath](../../TDCSG/Walls/StarCodePath.lean) gives the minimum
number of Penrose edges between vertices with normalized labels $a,b$.

$$
m=\sum_{i=0}^4 |a_i-b_i|.
$$

An edge changes the normalized label by a single signed basis vector.
Indeed the difference from this proposed step has zero projection, so
its entries are constant. Its weight has absolute value less than five,
forcing that constant to be zero. This proves the lower bound.

To choose a first step when $a\ne b$, take a bounded patch containing
both vertices and every unit neighbor of the first. It agrees with a
generic window. In that pentagrid, join interior points of the two
open cells by a segment. The [segment walk](../../TDCSG/Walls/PentagridWalk.lean)
gives a first adjacent label incident to some point of the segment.
For a positive step in direction $i$, the corresponding height must
reach at least $a_i$. It starts strictly below $a_i$ and varies affinely,
so the destination has $b_i>a_i$. A negative step gives $b_i<a_i$
by the other boundary of the same strip. The adjacent label has a
vertex in the original patch and the coordinate distance falls by one.
Restarting from that vertex proves equality.

With $d=\|P(a)-P(b)\|$ the same theorem series gives
$d\le m$ and $m^2\le 2d^2+81$. The first inequality uses the unit
edge length. For the second, Cauchy–Schwarz and Parseval bound $m^2$
by the squared weight difference plus twice the sum of squared physical
and internal differences. The weight difference has magnitude at most
three and the internal difference at most six.
