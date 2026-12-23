# Algebraic values along a power orbit

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Fix an integer $b\ge2$ and $r\in\mathbb Q[X]$ with $r(0)=0$. At every real algebraic
$0<x<1$,
$$
S_r(x)=\sum_{j\ge0} r(x^{b^j})
\quad\text{is algebraic over }\mathbb Q
\quad\Longleftrightarrow\quad
r(X)=q(X)-q(X^b)\text{ for some }q\in\mathbb Q[X].
$$
In the polynomial difference case the sum equals $q(x)-q(0)$.
This is `Mahler.isAlgebraic_weighted_iff`. The choice $b=2$, $r=X$
gives transcendence of the dyadic sum and then transcendence of the actual
principal collision infimum by its dyadic crossing identity.
See `PrincipalFloor.transcendental_dyadic` and
`PrincipalFloor.transcendental_threshold`. [Lean proof](../../TDCSG/Continuation/MahlerValue.lean)

## From finite cancellation to exact vanishing

Write $r=Xs$. The values of $s$ are bounded on the closed unit ball.
Since $j+1\le b^j$, a geometric majorant proves absolute convergence for
$|t|<1$ and gives $|S_r(t)|\le B|t|$ for $|t|\le 1/2$. Removing the
first $L$ terms leaves $v=S_r(t^{b^L})$. On $0<t\le 1/2$ this gives
$|v|\le B t^{b^L}\le B t^L$. These estimates also hold in complex norm.
[Series proof](../../TDCSG/Continuation/MahlerValueSeries.lean)

Let $S_L\in\mathbb Q[X]$ be the partial-sum polynomial. If $X^L$ divides
$P(X,S_L(X))$, polynomial translation gives
$$
P(X,S_L(X)+V)=X^L Q(X)+V F(X,V).
$$
Both $Q(t)$ and $F(t,v)$ are bounded on the compact ranges of their
arguments. Thus $|P(t,S_r(t))|\le C t^L$ for $0<t\le1/2$.
This is `exists_auxiliary_bound`. [Lean proof](../../TDCSG/Continuation/MahlerValue.lean)

Suppose $S_r(x)$ is algebraic. The height bound gives $H>1$ independent
of the degree bound $d$. Choose $d\ge1$ with $x^d H<1$ and take
$L=d^2$. The auxiliary polynomial of bidegree at most $(d,d)$ exists
because $L<(d+1)^2$. For $t_k=x^{b^k}$, the product
$|P(t_k,S_r(t_k))|H^{d b^k}$ is eventually bounded by
$C(x^d H)^{d b^k}$, which tends to zero. Every sufficiently late
nonzero sample would make that product at least one. Hence the samples
vanish on a tail and the polynomial difference criterion applies.
Conversely, the finite sums telescope and $q(t_k)$ tends to $q(0)$.
[Height and auxiliary bounds](holonomy-mahler-height.md)
[Tail criterion](holonomy-mahler-tail.md)

## Sparse returns

For arbitrary real $y$ and $0<x<1$, infinitely many zero samples of one
polynomial $P$ force every sample to be zero. The complex geometric
majorant makes $S_r$ analytic near zero. The same holds for
$F(z)=P(z,y-S_r(x)+S_r(z))$. Infinitely many hits at the nonzero points
$t_k\to0$ exclude the isolated-zero alternative. Local vanishing then
gives an eventual relation and the tail theorem removes the finite
prefix. In particular, when $r$ is outside the polynomial difference
case, each nonzero $P$ has finitely many hits. The bound for the analytic
germ uses $r(0)=0$.
[Lean proof](../../TDCSG/Continuation/MahlerValueSparse.lean)

## What the threshold reading recovers

At the principal collision infimum, a single exact real reading
determines the full Dirichlet character row up to one global
conjugation, for characters at any two positive levels. An inequivalent
pair could only tie at an algebraic weight. The presentation modulus
can vary even for equal rows, as levels 5 and 25 illustrate. Across all
levels the reading gap has infimum zero among distinct rows. The
principal readings at growing prime levels approach the level-one
reading, while the row at each prime level differs at that prime.
[Downstream controls](../../scripts/continuation/MahlerValue.lean)

A finite test of the polynomial difference condition would group the
nonzero exponents into chains $m,mb,mb^2,\ldots$ with $b\nmid m$.
The proposed test checks whether the sum of the coefficients on each
chain vanishes. This criterion and the sparse-return case $r(0)\ne0$
are follow-up questions.

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
caffeinate -i lake env lean scripts/continuation/MahlerValue.lean
~~~
