# Four pentagons from a five-dimensional cube

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $v_j=\zeta^j$, $K=\operatorname{conv}\{v_j\}$ and
$I(t)=\sum_j t_j v_{2j}$. The [projected slices](../../TDCSG/Walls/PenroseSlice.lean)
of $[0,1]^5$ at coordinate sums $1,2,3,4$ are respectively
$$
K,\quad -\varphi K,\quad \varphi K,\quad -K.
$$

At sum one, the coordinates are convex weights and every vertex occurs.
At sum two, consider the component along $v_i$. Exactly one direction
$v_{2j}$ equals $v_i$. Its coefficient is at most one. Every other
direction has component at most $d=(\varphi-1)/2$, so the component
of the sum is at most $2d+(1-d)=\varphi^2/2$.
The [supporting inequalities](walls-pentagon-hull.md) therefore put
$I(t)$ in $-\varphi K$. Conversely, placing one unit in each direction
$v_{i+2},v_{i+3}$ yields $-\varphi v_i$. Convexity gives the entire
scaled pentagon. Replacing each coordinate by $1-t_j$ negates the
projection and sends level $n$ to $5-n$, giving the remaining two slices.

## Open cubes

For a [generic shift](walls-penrose-generic.md), any selected point
$w=I(a)+u$ lies strictly inside its pentagon. The five strict inequalities
persist under multiplication by a common $r>1$ sufficiently near one.
Choose a closed-cube witness $t$ for $rw$ at level $n$.
Then
$$
r^{-1}t+(1-r^{-1})(n/5)\mathbf1
$$
has the same sum, projects to $w$ and has every coordinate strictly
between zero and one.

Adding the all-ones vector leaves both projections unchanged and raises
a label's weight by five. This identifies the negative weights $-2,-1$
with levels $3,4$. Conversely, an integral level of the open cube can
only be $1,2,3,4$. Thus the entire four-window set consists of the physical
projections of labels $a$ for which $I(a)+u$ has an open-cube witness
at coordinate sum $\sum_j a_j$.
