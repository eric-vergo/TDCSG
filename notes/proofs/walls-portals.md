# Why a bounded grid cannot fit at the fivefold threshold

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

At $R=\sqrt{3+\varphi}$ an orbit may be infinite. It is still too thin
to receive a large square grid with bounded edge lengths and bounded
multiplicity. [The finite obstruction](../../TDCSG/Walls/PortalGridObstruction.lean)
makes the quantifiers uniform. Given natural numbers $B,J$, there is an
$N$ such that for **every** $r\le R$ and every map of the $N$ by $N$
grid into the plane, at least one of the following happens.

* A horizontal or vertical step needs more than $B$ letters or cannot
  be realized at all.
* Some point has more than $J$ preimages in the square.

In particular an injective map of the infinite square lattice cannot
have bounded edge lengths. Restrict it to the finite square for $J=1$.
There are no assumptions on how the map is constructed.

The [grid definitions](../../TDCSG/Walls/PortalGrid.lean) use the two
positive steps and words in the four generators and inverses. Inverting
a word gives the reverse edge at the same cost. Deleting inactive
letters at the starting radius preserves the path at any larger radius.
It therefore suffices to argue at $R$. We may also increase the edge
budget by one to ensure $B>0$.

## Crossing a cut requires a point near a lens tip

Write $\zeta=\exp(2\pi i/5)$ and $P(a)=\sum_j a_j\zeta^j$. For a starting
point $z$ take $x=(z+1)/2$. The centre graph joins a weight-zero integer
label $a$ to $a+e_j$ when both projections lie in the closed disk of
radius $R/2$ about $x$. Weight is the sum of the coordinates.

Fix $\varepsilon>0$ and $\eta=\min(1/8,\varepsilon^2/2)$. For a crossing
$a\to a+e_0$ with $a_0=m$, the signed horizontal midpoint relative to
the window is

$$
H=\operatorname{Re}(P(a)-x)+1/2
 =(1+\varphi/2)m+1/2-\operatorname{Re}x+(\varphi-1/2)(a_1+a_4).
$$

The ratio $(1+\varphi/2)/(\varphi-1/2)=\varphi$ is irrational.
Recurrence of this rotation gives [levels with bounded gaps](../../TDCSG/Walls/PortalLevel.lean)
where $|H|>(\varphi-1/2)/2-\eta$ for every crossing. The gap bound $K$
works for all $x$.

If $H>0$, put $v=P(a)+1-x$ and inspect the upper endpoint. Otherwise
put $v=x-P(a)$ and inspect the lower endpoint. In both cases
$\operatorname{Re}v>\kappa-\eta$, where $\kappa=(2\varphi+1)/4$.
Another neighbour there gives $u=\zeta^j$ with $j\ne0$ and
$|v|,|v-u|\le R/2$. The real coordinate rules out $j=2,3$.
For $j=1,4$ put $t=1/2-(\varphi-1)/2$ and $v_*=1+tu$.
The [weighted square identity](../../TDCSG/Walls/PortalLens.lean) gives

$$
(1-t)|v|^2+t|v-u|^2
 = R^2/4+2(\operatorname{Re}v-\kappa)+|v-v_*|^2.
$$

Thus $|v-v_*|^2<2\eta\le\varepsilon^2$. Call $a$ a
[portal](../../TDCSG/Walls/Portal.lean) if it is a weight-zero label on
the cut and $P(a)$ lies within $\varepsilon$ of one of the four points
$x-v_*$ or $x+v_*-1$ from these two directions. Every crossing away
from a portal has an endpoint with only one neighbour.

## From words to walks between two cuts

Choose two such cuts $l\le-2$ and $h\ge2$. Remove all edges incident
to portals on either cut. A walk from $0$ or $e_0$ in the resulting
graph [stays within](../../TDCSG/Walls/PortalWalk.lean) $l\le a_0\le h+1$.
Indeed the starting vertex and its neighbours satisfy $l<a_0\le h$.
An edge leaving that region has a leaf endpoint, so a path without
backtracking can use such an edge only at the very end.

For words of length at most $M$, forbid the set $D$ of points

$$
-1 + 2(x-P(a))/\zeta^j
$$

for all portals on these cuts with $|a_1|\le M$ and all five orientations
$j$. The [frame argument](../../TDCSG/Walls/PortalFrame.lean) tracks an
output $y$ after $m$ letters by the equation
$2(x-P(a))=\zeta^j(y+1)$ with weight zero and $|a_i|\le m$.
The associated right centre is $a+e_j$. A left turn preserves $a$ and
changes the orientation to $j'$. A right turn preserves $a+e_j$ and
replaces $a$ by $a+e_j-e_{j'}$. Idle letters preserve both.

Whenever either centre lies in the window, the tracked path reaches it
from $0$ or $e_0$. A change between available centres uses the edge
joining them. Avoidance of $D$ excludes all removed edges, because
only the weight-zero endpoint can be a portal. For prefixes shorter
than $\min(-l,h)$ the coordinate bound alone excludes a portal.

Consequently, if every prefix of length at least $\min(-l,h)$ avoids
$D$, the output belongs to the strip $A$ of frames at either centre
with $l\le a_0\le h+1$ and $|a_1|\le M+1$, or equals the seed $z$.
The extra point covers starts outside both disks.

## An intact column reaches too many intact rows

Let $W$ be the number of distinct disk permutations represented by words
of length at most $B$ at $R$. The [counting argument](walls-portal-count.md)
chooses $0<n<N$ independently of the seed. With $M=3BN$, for every $x$
one can choose the two cuts so that

$$
Bn\le\min(-l,h),\qquad JW|D|<n,\qquad J(|A|+1)<N(N-n).
$$

The order matters. First take $N=Ln$ with $L$ sufficiently large to make
the strip too small. At fixed weight and first two coordinates there are
uniformly boundedly many labels in the window. Next choose the tolerance
small enough that portals on each cut near each tip must have widely
separated second coordinates. Finally take $n$ larger than the resulting
gap bound and place the cuts near $\pm(B+2)n$.

For a proposed map $f$ with fibers of size at most $J$, let $z=f(0,0)$.
Mark each cell from which any word of length at most $B$ reaches $D$,
including the empty word. Each of the $W$ permutations gives at most
$|D|$ starting sites, each with at most $J$ preimages. Thus fewer than
$n$ cells are marked. Some column $i<n$ and at least $N-n$ whole rows
are unmarked.

[Route a path](../../TDCSG/Walls/PortalGridPath.lean) first from $(0,0)$
to $(i,0)$ using at most $Bn$ letters, then along that column to an
unmarked row and across the row in either direction. The last two
segments avoid $D$ even at every intermediate letter. This includes
the point $(i,0)$ at the end of the first segment. The whole route
costs at most $3BN$, so every cell on every unmarked row maps into
$A\cup\{z\}$. These rows have at least $N(N-n)$ cells, contradicting
the last inequality.
