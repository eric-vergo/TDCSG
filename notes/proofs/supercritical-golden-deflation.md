# Density by golden deflation

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Set $\eta=e^{i\pi/5}$, $\varphi=(1+\sqrt5)/2$, $D=2\varphi$ and
$R_0=2\sqrt{4-\sqrt5}$. In the closed ball $B$ about zero of radius
$R\ge R_0$, join vertices differing by $D\eta^j$. A vertex is active
if it has a neighbour. Write $A$ for the active set.

**Every component meeting $A$ is dense in $A$.** More generally,
suppose $P$ holds at one active vertex and passes along every edge.
Then $A\subseteq\overline{\{u\in A:P(u)\}}$. Take $P$ to be
reachability by a finite walk to obtain the assertion about components.
The starting point and the target may lie on the rim.

In the namespace `TDCSG.Supercritical.GoldenBridge`, apply
[`active_mem_closure`](../../TDCSG/Supercritical/GoldenDeflation.lean)
to [`transport`](../../TDCSG/Supercritical/GoldenBridge.lean).
The latter says that $P$ passes between active vertices differing by
a short step $2\eta^j$. The proof below works entirely in the ball.
An application to a disk action must still specify how vertices and
edges represent physical states and moves.

## Filling the isolated vertices

For any length $t\ge0$, take the step nearest the direction toward zero.
The angular error is at most $\pi/10$, with cosine at least $0.95$.
Thus for $s=|x|$ some $j$ satisfies
$$
 |x+t\eta^j|^2\le s^2+t^2-1.9ts.
$$
For $t=D$ and $s\ge2$, the right side is at most $s^2$.
For $0.65\le s\le2$, convexity bounds it by its endpoint values,
both below $2.65^2$ since $3.23\le D\le3.24$.
As $R\ge2.65$, every isolated vertex $x$ satisfies $|x|<0.65$.

All ten short neighbours of such an $x$ therefore lie in $B$.
They form a cycle of long edges by the identity
$$
 x+2\eta^i+D\eta^{i+4}=x+2\eta^{i+3}
$$
and coprimality of three and ten. In particular, all are active.
Keep $P$ on $A$ and declare $P^*(x)$ at an isolated vertex when
$P$ holds on the whole cycle. A short step arriving there from a
vertex satisfying $P$ gives the whole cycle by propagation. A short
step leaving there uses the definition. The bridge handles the
remaining case, with both endpoints active.

## Smaller steps

In the ball of radius $\varphi R$ use $Q(z)=P^*(z/\varphi)$.
Every long step there corresponds to a legal short step in the
original ball whenever both endpoints pass their ball tests.
Every vertex of the larger ball is active. Indeed, the inward estimate
at $t=D$ gives a squared norm at most $\max(s^2,D^2)$ and
$D\le\varphi R$. The bridge gives short steps for $Q$ everywhere.
Repeated rescaling yields invariance of $P^*$ under each legal
$t\eta^j$ with $t=2\varphi^{-n}$, $n\ge0$.

## Two inward walks

Fix an interior target $y$ and choose such a $t$ with $4t<R-|y|$.
When $s>2t$, an inward step decreases squared norm by at least $t^2$.
Starting at the given vertex we reach $u$ with $|u|\le2t$ and $P^*(u)$.
Likewise descend from $y$ to $v$ with $|v|\le2t$. Reverse the second
walk and translate it by $e=u-v$. Each translated vertex has norm
at most $|y|+4t$, so the walk is legal. It ends at $y+e$ satisfying
$P^*$ within $4t$ of $y$.

[The Lean proof](../../TDCSG/Supercritical/GoldenDeflationSteps.lean)
encodes the second walk by propagating the predicate
$$
 v\longmapsto \forall e,\quad |e|\le4t\implies
 \big(P^*(v+e)\implies P^*(y+e)\big)
$$
in the ball of radius $|y|$. The reverse of direction $j$ has index
$j+5$. Letting $t$ tend to zero proves the interior density statement
`mem_closure_of_short`.

## Recovering the boundary

On the interior of $A$, approximants can be taken inside $A$ by
openness. There $P^*$ implies $P$. Each active target belongs to
a closed convex lens $B\cap(B-D\eta^j)$ contained in $A$.
Its midpoint $-D\eta^j/2$ lies strictly inside both balls since
$\varphi<R$. The lens is the closure of its interior, which gives
the same density at every active target.
