# Four consecutive observations recover Penrose patches

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Take four consecutive uncoloured observations $W_k,\ldots,W_{k+3}$
from $9$, each at its own stage's Fibonacci budget and scale.
Form $A_j=W_j\cap W_{j+2}$ for $j=k,k+1$. Write $Y(S)$ for the
points $z$ such that $z-\zeta^i\in S$ in all five unit directions.
The recovered point set is

$$
Y(A_k)\ \cup\ \tau Y(A_{k+1})\ \cup\ (-\tau)Y(A_k)\
\cup\ (-1)Y(A_{k+1}),\qquad \tau=\varphi-1.
$$

**In every fixed ball, the recovered patch eventually equals the
one-sided Penrose patch of the same parity.** More precisely, there is
a stage threshold and a positive tolerance for the displacement.
At every later stage, for every positive disk radius and every positive
$\varepsilon$ below that tolerance, the recovered set agrees on the ball
with the [four-window model](walls-penrose-window.md) at internal
displacement $(-1)^k\varepsilon$. See
[the two uniformity theorems](../../TDCSG/Walls/ObserverPenrose.lean).

## Why the tolerances are uniform

A recovered point of norm at most $R$ can require a test at distance
at most $\varphi R+1$. Indeed, undoing the smallest scale costs a
factor $\tau^{-1}=\varphi$, then testing a neighbour costs one unit.
Work on that larger ball throughout.

The [two-stage intersection](walls-offset.md) eventually gives an
alternating decagon, and its [boundary rule](walls-offset-shift.md)
agrees label by label with a sufficiently small real shift of the
appropriate sign. A shift of norm at most one changes any unit
component by at most one. The decagon has apothem $1+\varphi/2$, so
every shifted candidate lies in the doubled unshifted decagon. This
bounds the internal norm by $4\varphi$ and leaves finitely many labels.
Any label satisfying the alternating test also lies in that finite set
since it passes for some sufficiently small shift. Take one tolerance
over the finite set and both signs.

For $u=(-1)^k\varepsilon$, the four neighbour tests require internal
shifts $u,-u/\varphi,u/\varphi,-u$ respectively. The first and third
use the sign at $k$, the second and fourth the sign at $k+1$.
Both $\varepsilon$ and $\varepsilon/\varphi$ are within tolerance.
The four-window formula now gives the claimed equality. Taking the
eventual membership decision as $\varepsilon$ decreases to zero
defines the fixed one-sided limit for each parity.
