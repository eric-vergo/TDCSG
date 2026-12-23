# Sharp affine clearance in a dense disk

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Let $k\ge 2$, $R>0$, and $\epsilon>0$. Suppose the closure of the
available set $S\subseteq\mathbb C$ contains the closed disk with center
$c$ and radius $R$. If $\epsilon<R\sin(\pi/(4k))$, there is a width
$2k$ affine register using $8k$ distinct endpoints in $S$. One
$k$-dimensional encoder recovers every known singleton erasure.
Each occupied word has a cut with clearance at least $\epsilon$ at
every endpoint. If $S$ lies in the closed disk, the inequality is
necessary even when the width is arbitrary.
[Lower bound and equivalence](../../TDCSG/Tensor/ClearanceLower.lean) ·
[Strict upper bound](../../TDCSG/Tensor/Clearance.lean)

Put $\delta=\pi/(4k)$. For bit $i$ and link label $a\in\{0,1\}$,
write $j=ak+\lfloor i/2\rfloor$. Its two endpoints are on the
opposite rays with direction angle $(2j+1)\delta$. Choose the $8k$
radii individually and distinctly in $(\epsilon/\sin\delta,R)$.
For a logical index $t$ and a complement flag $b$, put $r=bk+t$.
The cut through $c$ with normal angle $2r\delta-\pi/2$ has signed
projection $\rho\sin((2r-2j-1)\delta)$ on the positive ray at radius
$\rho$, measured relative to $c$. The sign is positive precisely when
$j<r$. The absolute angle in the sine lies in $[\delta,\pi-\delta]$,
so both endpoints have clearance strictly greater than $\epsilon$.
The two link signs give the paired-prefix word at $(t,b)$. The
complementary-pair columns supply normalization and exact recovery.
[Code proof](../../TDCSG/Tiling/PatternCapacityLower.lean) ·
[Knill and Laflamme’s recovery criterion](https://arxiv.org/abs/quant-ph/9604034)

Distinctness and the finitely many strict projection inequalities
hold in a common open neighborhood of the constructed tuple. This
neighborhood meets the product of copies of $S$, since the tuple
lies in its closure. The same cuts and encoder apply to the perturbed
tuple. This use of density is qualitative. A word-length bound for
realizing the endpoints in a dynamical orbit would require a
quantitative approximation result.

The public checks give a qubit in an open unit disk with nonzero
center at clearance $\sin(\pi/8)/2$, rule out width three at that
clearance, and exclude $\sin(\pi/8)$ at every width. The checked
declarations use only standard Lean axioms.
[Lean checks](../../scripts/tensor/ClearanceLower.lean)
