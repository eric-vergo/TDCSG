# A one-site Borel fold with exact orbit labels

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Fix a Penrose side $P$ and let $R=\sqrt{3+\varphi}$. There is a Borel
embedding of the whole complex plane into the union of the two closed
radius-$r$ disks with the following properties exactly when $r>R$.

* The image has zero area. The inverse on that image is Borel.
* Two encoded points are in the same disk orbit exactly when their
  displacements from their selected nearest vertices agree.
* One finite bound on disk turns per edge works on the whole Penrose graph.

The exact statement is
[planeFold_iff](../../TDCSG/Walls/PlaneFold.lean). The vertex edge
condition is essential for its lower bound. At or below $R$ even the
restriction to the vertices contradicts the
[finite patch obstruction](walls-portal-penrose.md).

## Selecting a vertex

Write $p(x)$ for a nearest vertex and $u(x)=x-p(x)$. To find a minimizer,
restrict to the finite patch of vertices in the closed ball of radius
$\varphi-1$ about $x$. The covering theorem ensures this patch is
nonempty. Break ties by taking the first minimizer in a fixed enumeration
of the countable vertex set. Each test compares the candidate's distance
with that of every vertex, a countable intersection of closed conditions.
The first successful index and hence both coordinates are Borel.
[Address proof](../../TDCSG/Walls/PlaneFoldAddress.lean)

Every vertex selects itself. More generally choose a positive lower bound
$d$ for distinct vertex distances. If $|u|<d/2$, then $p+u$ selects $p$
for **every** $p\in P$. The triangle inequality rules out a different
nearest vertex within distance $|u|$.

## All charts at once

Take a test radius $s<r$, a tolerance $\rho>0$ and a sufficiently deep
deflation $n$ from the
[uniform cloud words](../../TDCSG/Walls/StarCodeCloud.lean).
Let $A_n$ denote the deflated internal coordinate centred at $c=-E$.
Choose a [Borel transversal](walls-transversal.md)
$\eta\colon\mathbb C\to\overline B(c,\rho)$. An unrestricted word taking
$\eta(u)$ to $\eta(v)$ forces $u=v$ and acts identically on the plane.

The [full chart](../../TDCSG/Walls/PlaneFoldChart.lean) is

$$
C(p,u)=A_n(p)+(\eta(u)-c),\qquad (p,u)\in P\times\mathbb C.
$$

At every radius at least $s$, the orbit of $C(p,u)$ equals that of
$\eta(u)$ by the cloud words. Any actual word joining seeds reduces at
its starting point to an unrestricted word by deleting inactive turns.
The transversal therefore separates different displacements. For a fixed
displacement, injectivity of $A_n$ separates the vertices. Each orbit
contains infinitely many distinct chart values, so none of these values
can lie outside both disks, where all turns are idle.

The product map is measurable because the vertex set is countable and
$\eta$ is Borel. The Borel injection theorem gives a measurable inverse
on its image. This argument applies to the full product before restricting
to selected charts. Distinct vertices give disjoint translates of the
same seed range inside bounded disks. The seed range must have area zero,
and so does their countable union.

For each signed edge direction a single disk word carries $C(p,u)$ to
$C(p+d,u)$ simultaneously over all vertices with that edge and all
displacements. More generally one word for a pair of vertices works for
all displacements. The transversal excludes nonidentity stabilizers of
each seed, so the [word length lower bound](walls-star-lower.md) also
applies. The minimum actual length $m$ obeys

$$
2\varphi^n |p-q|\le m\le B\lceil |p-q|\rceil
$$

with a common $B$, independent of $p,q,u$ and the operating radius above
the test radius.

## The selected image

Set $F(x)=C(p(x),u(x))$. Recovery gives $x=p(x)+u(x)$. For equal
residuals, $x-y=p(x)-p(y)$, so the same metric bounds hold with
$|x-y|$ in place of $|p-q|$. In particular, the disk $|u|<d/2$
parametrizes distinct orbits containing entire translated copies of
the Penrose graph in the selected image, all with a common edge bound.

Selection matters. A formal pair $(p,u)$ represents the selected value
at $p+u$ only if that point selects $p$. Moving the full chart along an
edge keeps the displacement fixed. The selected value at the translated
point agrees with that move exactly when it keeps the same displacement.
The construction gives Borel recovery without any continuity or numerical
stability guarantee. Its image has empty interior, since every nonempty
open set has positive area.

In fact, for **each** nonzero translation $t$, some $x$ has $F(x+t)$
outside the orbit of $F(x)$. Otherwise $u(x+t)=u(x)$ for all $x$. The
zero set of $u$ is the vertex set, so this would make $t$ a period.
This argument still rules out a choice of word depending on $x$.
[Motion limit](../../TDCSG/Walls/PlaneFoldLimits.lean)
