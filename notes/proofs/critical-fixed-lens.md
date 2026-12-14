# Three blocks and one fixed lens

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

## The reduction in Lean

Use closed disks centered at $-1,1$ with one common radius.
Write $\ell(p)=\max(|p+1|,|p-1|)$ and let $E$ consist of seeds $p$
whose orbit at $t=\ell(p)$ never visits $\{\ell<t\}$. For **any positive
orders** a test for membership in $E$ takes at most three blocks along
each path. A block is a power of one rotation with exponent from zero
through its order minus one, started in the closed overlap.

1. Take $p$ and every double-rim corner reached from $p$ in one block.
2. From each such point take every block ending in the closed overlap.
3. From each endpoint take every block. Reject if any result has $\ell<t$.

Thus a rejection has a legal witness of length at most
$3(\max(m,n)-1)$. There are at most three distinct starting points
in step 2, so testing costs $O((m+n)^2)$ geometric comparisons after
deduplication. See [FixedLensRim](../../TDCSG/CriticalRadius/FixedLensRim.lean),
theorems **mem_rimSeeds_iff**, **mem_rotOrbit_iff** and **finite_orbit_entry**
in the namespace **TDCSG.CriticalRadius.FixedLens**.

Why is acceptance sufficient? Include the reflections of the starting
points across the real axis. Conjugation reverses turns and preserves both
distances, so these additional tests pass as well. This uses no assumption
that a point can reach its reflection. Consider all overlap points reached
from this enlarged list by a block on a rim. The seed belongs to this
finite set. A further block on that rim stays on the same cycle. Changing
rims at a corner also stays in the list of cycles, since the two corners
are conjugates and the first corner is reached from the seed or its
reflection. For a block about a strictly closer center, every endpoint
still in the overlap has the *same* two distances as its starting point.
The test excludes strict descent, so the other distance must still be $t$.
The endpoint is the starting point or its conjugate, even when one distance
is zero. Taking both full cycles from all these overlap sites gives a finite
set preserved by both disk permutations. Every point of this set passes
$\ell\ge t$.

For **admissible** orders let $f(p)$ be the least radius giving $p$ an
infinite orbit and $A=\sup_{p\in E}\ell(p)$. The function $f$ is 1-Lipschitz
by replay. Every $p\in E$ has $\ell(p)<f(p)\le U$ by finiteness and
universal overlap persistence. On either $K=\overline E$ or
$K=\{\ell\le A\}$, [FixedLens](../../TDCSG/CriticalRadius/FixedLens.lean)
proves
$$
 F=\min_K f,\qquad U=\max_K f,\qquad T=\max(2,U).
$$
Minimize $\ell$ over infinite seeds in the overlap at $F$. Replay
at $F$ shows that this minimum belongs to $E$. For $F\le r<U$, minimize
$\ell$ on a finite orbit meeting the overlap at $r$. That minimum
belongs to $E$ and has $f>r$. Thus $U$ is a supremum on $E$ and
a maximum on either compact domain. The [mixed example at orders four and six](referee-report-tangent-lens.md#three-blocks-can-be-necessary)
shows that $E$ can fail to be closed.

Let $f_k(p)$ be the least radius giving at least $k+2$ distinct active
affine frames at $p$. [FixedLensFrames](../../TDCSG/CriticalRadius/FixedLensFrames.lean)
proves attainment and the same Lipschitz bound using short supports.
Use $B\ge\max(2,U)$, $L\ge1$, $N=\operatorname{lcm}(m,n)$ and the
[frame coefficient](critical-frame-rate.md) $D$. If
$k+2>D L^{8(\varphi(N)/2-1)}$, then $0\le f-f_k\le3/L$ on $K$.
Writing $a=\min_K f_k$, $b=\max_K f_k$, the three differences
$$
 F-a,\quad U-b,\quad T-\max(2,b)
$$
all lie in $[0,3/L]$. Theorems **threshold_gaps** and **closure_gaps**
cover the lens and the closure respectively. [Examples](../../TDCSG/CriticalRadius/FixedLensExamples.lean)
check tangency, a minimizing seed at seven and the mixed pair $(5,10)$.

## Polygonal recognition and field bounds

Take $H=\mathbb Q(\zeta_N)$ and $H^+=H\cap\mathbb R$. Use real coordinates
$p=x+y\zeta_N$. The Euclidean inner product in this basis has diagonal
entries one and off-diagonal entry $\operatorname{Re}\zeta_N\in H^+$.
Every tested word is an isometry $p\mapsto up+v$ with $u,v\in H$,
so every disk comparison pulls back to a squared distance to a point
of $H$. Split the maximum defining $\ell(p)$ into its two branches.
Subtracting two squared distances cancels the common quadratic term.
Thus the three-block test uses only affine signs over $H^+$.

Lean proves that each entry maximizer on $\overline E$ lies in $H$ and
that the squared fixed-lens radius $A^2$ lies in $H^+$. The proof
finds three distinct tied cyclotomic centers even when the maximizer
itself fails the three-block test. It moves nearby passing seeds while
preserving both signs of every test. [Arithmetic of the fixed lens](critical-orbit-dimension.md#arithmetic-at-a-maximum)

Keep all nonempty sign cells passing the test, including edges and
vertices, discarding identically constant comparisons. Each cell is
bounded since $\ell<U$ there. Its closure is obtained by weakening
its strict inequalities, as shown by interpolation toward any point in
that cell. Taking this finite union gives $\overline E$. Its polygon
vertices, including endpoints of segments and singleton cells, belong
to $H$ by linear elimination. Convexity puts the maximum of $\ell^2$
at a vertex, hence $A^2\in H^+$. This gives a procedure using lines
alone. Weakening all tests before checking which cells occur can add
spurious points.

For $K=\overline E$ the same field contains $a^2$ and $b^2$ at every
finite index. Indeed [short supports](critical-projection-height.md)
express $f_k$ as a minimum over finitely many nonempty supports of
the largest distance to a support center. The centers lie in $H$.
Refine by every pairwise bisector so the winning distance is fixed
on each cell, hence also on its closure by continuity. Its maximum
occurs at a vertex. For the minimum also check the center itself when
inside and its perpendicular projection onto each supporting line
when on the edge. The Gram matrix above keeps every candidate in $H$.
This argument concerns polygonal $K$. The circular lens can have
different finite extrema.

## What remains for algebraicity

For admissible mixed or equal orders, $U^2\notin H$ implies $A<U$.
A seed in $\overline E$ attaining $f=U$ lies strictly inside both disks.
It is a local maximum because the closed orbit of every nearby seed
is infinite at $U$. A finite strict orbit there would force $U^2\in H$.
In the closure of each such strict orbit, the boundary-free local
maxima have Hausdorff measure at least $1/(2N)$ at exponent
$1/(\varphi(N)/2-1)$. The arithmetic of $U$ still requires a separate
argument. [Hausdorff measure of critical seeds](critical-orbit-dimension.md) ·
[Independent review](referee-report-dimension-crop.md)
A useful next test is whether maximizing cells stabilize on a finite
family of active distance comparisons, including ties at their vertices.
