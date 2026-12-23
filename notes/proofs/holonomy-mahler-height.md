# A lower bound at algebraic samples

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Fix $b\ge2$, a rational polynomial $r$, and algebraic real $x,y$.
Write $t_k=x^{b^k}$ and $u_k=y-\sum_{i<k}r(t_i)$, as in the
[tail criterion](holonomy-mahler-tail.md). There exists $H>1$ such that
for every $d\ge1$ and every rational polynomial $P(X,Y)$ of degree at
most $d$ in each variable, all sufficiently late samples satisfy
$$
z_k=P(t_k,u_k)=0\qquad\text{or}\qquad |z_k|H^{d b^k}\ge1.
$$
The starting index may depend on $P$. In
[`TDCSG.Continuation.Mahler`](../../TDCSG/Continuation/MahlerHeight.lean),
`power_bound` follows from `log_bound`, which gives
$-\log|z_k|\le C_P+d b^k A$ for every nonzero sample, with $A>0$
independent of $P,d,k$.

Use Mathlib’s logarithmic height $h$ on $\mathbb Q(x,y)$. The
[power tuple](../../TDCSG/Continuation/MahlerHeightPolynomial.lean)
$(1,a,\ldots,a^D)$ has height at most $D h(a)$ by taking coordinates
from its predecessor multiplied by $(a,1)$. Products of coordinates
from the two power tuples feed a linear map with output $(P(a,c),1)$.
Thus `logHeight_eval₂_le` charges $D h(a)+E h(c)$ plus a fixed
coefficient cost in bidegree $(D,E)$. This dependence on the degrees
allows the quadratic cancellation order in the auxiliary construction.

Apply the bound to $r$ in the recurrence $u_{k+1}=u_k-r(t_k)$.
The inequality $b\ge2$ lets `logHeight_orbit_le` absorb the added
cost at each step, giving $h(t_k)+h(u_k)\le b^k A$. Retaining the
real embedding in the height of the reciprocal gives
`neg_log_le_logHeight` and finishes the estimate.

[Checked examples](../../scripts/continuation/MahlerHeight.lean) include a genuine
zero, a negative remainder and the exact exponent for $X^d$ at
$x=1/2$. A sufficiently small positive rational constant defeats any
fixed starting index shared by all polynomials. No convergence or
restriction on $x$ enters the estimate. An upper bound of higher order
is needed to force the zero alternative.

## How much finite cancellation is possible?

For every $S\in\mathbb Q[X]$ and $L<(d+1)^2$,
[`auxiliary`](../../TDCSG/Continuation/MahlerAuxiliary.lean) gives a
nonzero polynomial $P$ of bidegree at most $(d,d)$ with
$X^L\mid P(X,S(X))$. Its $(d+1)^2$ coefficients map linearly to the
first $L$ coefficients after substitution. The kernel is nontrivial.
The bound is sharp for each $d$. When $S=X^{d+1}$, the term $X^iY^j$
lands at the distinct index $i+(d+1)j$. Vanishing through all
$(d+1)^2$ positions forces $P=0$ by `auxiliary_sharp`.

[Lean checks](../../scripts/continuation/MahlerAuxiliary.lean) use the actual partial
sum with $L=d^2$. They also test $d=1$. At $S=X^2$, $XY$ achieves
order three and no nonzero test reaches four. At $S=X$, $Y-X$ works
at every order. For $r(0)=0$ the
[analytic bound](../../TDCSG/Continuation/MahlerValue.lean)
then gives $|P(t,S_r(t))|\le C t^L$ for $0<t\le1/2$.
At a real algebraic $0<x<1$, choose $d$ with $x^d H<1$ before
choosing $P$. After multiplying by $H^{d b^k}$ the resulting
upper bound $C(x^d H)^{d b^k}$ tends to zero. Under the assumption
that $S_r(x)$ is algebraic the lower bound forces exact vanishing
at every sufficiently late sample.

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Continuation.MahlerHeight TDCSG.Continuation.MahlerTail TDCSG.Continuation.MahlerAuxiliary
lake env lean scripts/continuation/MahlerHeight.lean
lake env lean scripts/continuation/MahlerAuxiliary.lean
~~~
