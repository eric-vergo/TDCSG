# A unique pulled-back boundary center

Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol

## Proved in Lean

Let $R$ be a transcendental critical radius. Suppose a critical switch ray with seed $p$
has finitely many heights $t_i=\operatorname{Im}((a_i-p)/V)$ for a unit direction $V$.
Let $Y$ differ from some $t_j$ by a real algebraic number. Suppose a normalized width
relation in this height class has at least three heights in its support. Consider **any**
$x$ with $|x|=R$ and $\operatorname{Im}(-x/V)-Y$ algebraic.

Every nonzero real linear form with algebraic coefficients has transcendental value at
$x$. Indeed, write $u=-x/V$ and let $K$ be the field of real algebraic numbers. The
direction $V$ is algebraic and $\operatorname{Im}u$ is a transcendental element of
$K(t_j)$. An algebraic value of the linear form would either make this height algebraic
or put $\operatorname{Re}u$ in $K(t_j)$. The latter would give $R^2\in K(t_j)$, excluded
by [the width support theorem](../../TDCSG/CriticalRadius/SplitChord.lean).

For a nonzero algebraic translation $\delta$, the equation $|x+\delta|=R$ would give
$2\operatorname{Re}(\bar\delta x)=-|\delta|^2$, contradicting the linear form result.
Consequently a reachable frame $f(z)=\alpha z+b$ sends $d+x$ to the circle about $e$
exactly when $f(d)=e$. The new offset is then $\alpha x$ with $\alpha^n=1$. Two distinct
offsets in the height class have disjoint full orbits for every choice of disk labels.
Indeed, an algebraic affine map between them would give an algebraic value of
$\operatorname{Im}((\alpha-1)x/V)$, forcing $\alpha=1$, and the translation must vanish.

At prime power orders, all contacts are on the original circle. To see why, normalize
two distinct centers $d,e$ to $0,1$. A frame sends $0$ to $P(\zeta)$ for an integer
polynomial with $P(1)=0$, where $\zeta$ is the basic rotation factor. A rotation replaces
$P$ by $XP$ or $1+X(P-1)$. If $P(\zeta)=1$, then $\Phi_n$ divides $1-P$. At $n=\ell^k$
with $\ell$ prime and $k>0$, evaluation at $1$ would give $\ell\mid 1$. All rotations
about the original center are attainable by iterating its disk move.
[Lean proofs](../../TDCSG/CriticalRadius/UniqueBoundary.lean)

## Counting paths that rejoin

For two fixed labelled states, a history is the full list of states between them
in a limit of arbitrarily late shifts of the ray. For a preferred switch ray,
[the comparison of limiting blocks](../../TDCSG/CriticalRadius/RayRejoin.lean)
shows that the set of boundary centers visited determines this list.

The possible boundary centers are finite even at an algebraic radius. Subtracting
the starting center puts them among cyclotomic integers on a fixed circle. If
there are three distinct such points, both the initial offset and the squared
radius belong to the rotation field. A transcendental radius therefore allows at
most two possible boundary centers, hence at most four histories.

Under the width hypotheses above, the translation obstruction leaves at most one
center over all limiting rays through a given state. If two histories between the
same endpoints differ, one visits that center and the other is strictly active at
every step. [Lean proofs](../../TDCSG/CriticalRadius/RejoinCount.lean)

## Disjoint limiting continuations

Take a critical ray at any nonzero order. A labelled state records both the
pulled-back center and its disk label. A limit is obtained by starting the
ray arbitrarily late and taking a limit of the resulting sequences. The
[branching alternative](../../TDCSG/CriticalRadius/DisjointLimits.lean) proves
that at least one of the following occurs.

1. Two limits have the same first state and share no labelled state after it,
   even at different indices.
2. Two distinct limiting boundary offsets $x,w$ give points $d+x,e+w$ in one
   infinite physical orbit for suitable disk labels $d,e$. A sequence of
   allowed moves takes the first to the second by a translation. The difference
   $w-x$ lies in $2\mathbb Z[\zeta]$.

For a transcendental radius on finitely many parallel lines the second
possibility gives $R^2\in K(t_j)$ for every visited height. Thus under the
width hypotheses the **original** ray has disjoint limiting continuations.
At prime power orders their positive tails even have disjoint sets of
pulled-back centers.

The [general synchronization theorem](../../TDCSG/CriticalRadius/RayLimits.lean)
gives disjoint limiting continuations at a transcendental critical radius
for every switch ray and every limit of late shifts. It needs no width,
line or shortest-path hypothesis. The common starting state may differ
from the initial state of the original ray. See the
[argument using recurrent limits](recurrent-rays.md#disjoint-continuations-for-every-critical-ray).
On finitely many parallel lines one can also choose a
[preferred replacement](../../TDCSG/CriticalRadius/PreferredLimits.lean)
on those lines from the original initial state.

## Boundary branches at order seven

At order seven each point on a critical circle with infinite physical orbit has
at most two rotations about that center in the opposite closed disk. This bound
holds without assuming transcendence. Such a rotation must have inward radial
projection greater than $1.02$. A smaller projection puts the point within
$0.083$ of a circle crossing, where the [finite-orbit certificate](../../TDCSG/CriticalRadius/SevenTipOrbit.lean)
applies. Thus two qualifying unit factors $u,v$ must have $|u+v|>1.25$.
Among distinct seventh roots only cyclic neighbors meet that inequality.
Three distinct roots cannot all be neighbors of one another.

The same bound applies to switches from a limiting boundary state. Under the
width hypotheses, a full orbit with a strict split has exactly two boundary
points with infinite strict orbits, and these strict orbits are disjoint.
[Lean proofs](../../TDCSG/CriticalRadius/SevenBoundaryBranches.lean)

## Open question

Can a ray with the stated width hypotheses exist? The restrictions on exact
boundary contacts and the existence of disjoint limiting continuations leave
this open. They do not settle algebraicity of the critical radius for all orders.
