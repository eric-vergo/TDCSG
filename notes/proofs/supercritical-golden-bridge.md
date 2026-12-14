# A short decagonal edge can be crossed in six long steps

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Put $\varphi=(1+\sqrt5)/2$, $\eta=e^{i\pi/5}$, $D=2\varphi$ and
$R_0=2\sqrt{4-\sqrt5}$. In a closed ball of radius $R$, allow long
steps $D\eta^j$ and short steps $2\eta^j$. Call a vertex active if
it has at least one long neighbour in the ball.

**Bridge.** For $R\ge R_0$, the endpoints of any short edge between
active vertices can be joined inside the ball by at most six long
edges. In reverse, at every radius a long edge can be replaced by
two short edges with their intermediate vertex strictly inside.

[Lean transport theorem](../../TDCSG/Supercritical/GoldenBridge.lean) ·
[Reverse subdivision](../../TDCSG/Supercritical/GoldenBridgeReverse.lean) ·
[Identity $R_0=\varphi U_{10}$](../../TDCSG/Supercritical/TenCoverExact.lean)

Lean proves the forward statement in terms of predicates preserved
by legal long steps. Taking reachability from the first endpoint as
the predicate gives a path. The length bound follows by counting the
steps in the six routes below. The formal theorem leaves the length
unspecified.

## Six routes

Translate and rotate to put the endpoints at $p=-1$, $q=1$.
Negating and exchanging the endpoints if needed, then conjugating
if needed, puts the centre in the first quadrant. All these changes
preserve the set of permitted directions. Write
$h=2\varphi\sin(\pi/5)$, so $h^2=\varphi+2$. Use **scaled coordinates**
$(u,v)$ for $u+ihv$, including for the centre $(x,y)$. The squared
distance test at a vertex $V=(u,v)$ is

$$
d_V=(x-u)^2+(\varphi+2)(y-v)^2\le R^2.
$$

Call such a vertex covered. Here are the interior vertices of the routes.

| Vertex | Coordinates | Vertex | Coordinates |
|---|---|---|---|
| $A$ | $(\varphi,1)$ | $B$ | $(-\varphi,1)$ |
| $C$ | $(0,\varphi)$ | $D'$ | $(\varphi+1,1-\varphi)$ |
| $E$ | $(1-\varphi,1-\varphi)$ | $F$ | $(2-\varphi,1)$ |
| $G$ | $(1-2\varphi,0)$ | $H$ | $(\varphi,-1)$ |
| $I$ | $(\varphi+1,\varphi-1)$ | $J$ | $(1-\varphi,\varphi-1)$ |
| $K$ | $(2,\varphi)$ | $L$ | $(\varphi+2,1)$ |
| $M$ | $(1+2\varphi,0)$ | | |

The step indices run from $p$ to $q$ and are read modulo ten.

| Interior vertices | Step indices |
|---|---|
| $A,B$ | $1,5,9$ |
| $C$ | $2,8$ |
| $A,D',E,F,G$ | $1,8,5,2,6,0$ |
| $H,I,J,K$ | $9,2,5,1,7$ |
| $A,D',L$ | $1,8,2,6$ |
| $A,M$ | $1,9,5$ |

Reflect a covered neighbour of $q$ upward if necessary. Its distance
cannot increase, so at least one of $B,C,G,K,L,M$ is covered. If $B$
is covered so is $A$, since $x\ge0$. If $C$ is covered the two-step
route works. Assume both $B$ and $C$ fail.
[Coordinates](../../TDCSG/Supercritical/GoldenBridgeBasic.lean) ·
[Route checks](../../TDCSG/Supercritical/GoldenBridgeRoutes.lean)

## Western neighbour

If $G$ is covered, $d_B>d_G$ gives $0\le x<1$ and
$(\varphi+2)y<(\varphi-1)(1-x)$, so $0\le y<0.18$.
For $A,E,F$ the two coordinate differences have absolute values at
most $\varphi$ and $1$, respectively. Hence their squared distances
are at most $2\varphi+3<R_0^2$.

Put $b=2\varphi-3=\sqrt5-2$. Two tests meet at $(b,0)$.

$$
\begin{aligned}
d_B-R_0^2&=(x-b)(x+b+2\varphi)-(\varphi+2)y(2-y),\\
d_{D'}-R_0^2&=-(x-b)(5-x)+(\varphi+2)y(2\varphi-2+y).
\end{aligned}
$$

If $x-b\le7y/5$, then $d_B\le R_0^2$ since
$7(x+b+2\varphi)/5\le(\varphi+2)(2-y)$. Otherwise $d_{D'}\le R_0^2$
since $(\varphi+2)(2\varphi-2+y)\le7(5-x)/5$. Both comparisons follow
from $1.61<\varphi<1.62$ and the bounds on $x,y$. The failure of $B$
therefore supplies $D'$.

## Eastern neighbours

If any of $K,L,M$ is covered, comparison with $C$ gives $x>1$.
Then $A,I,J$ are no farther than $p$, by expanding the squares. This
settles $M$. For $L$ use $d_{D'}-d_L=d_p-d_C<0$.

It remains to handle $K$ when $L$ fails. If $H$ fails too, $d_C>d_p$
and $d_H>d_p$ give

$$
x+(3\varphi+1)y<2\varphi+1,\qquad
(\varphi+1)(x-1)<(\varphi+2)y.
$$

Hence $0\le y<1$ and $1<x<1+2y$. These bounds put the centre inside
the triangle $CHL$. Its three positive barycentric weights before
division by $4\varphi+2$ are

$$
2+2\varphi-2x+2y,\qquad
(\varphi+2)(\varphi-y)-(\varphi-1)x,\qquad
(\varphi+1)x-\varphi(\varphi-y).
$$

The circumcentre is $O=(2\varphi-2,2-\varphi)$ and the circumradius
is $R_0$. With the normalized weights the mean of $d_C,d_H,d_L$ is
$R_0^2-d_O\le R^2$. Thus the three tests cannot all fail, and $H$
is covered. [Distance identities and inequalities](../../TDCSG/Supercritical/GoldenBridgeGeometry.lean)

## Reverse subdivision

The two short vectors $2\eta^{j+1}$ and $2\eta^{j-1}$ sum to $D\eta^j$.
For a long edge with midpoint $m$, their two possible intermediate
vertices are $m\pm2i\sin(\pi/5)\eta^j$. Their mean squared distance
to the centre $z$ is $|m-z|^2+4\sin^2(\pi/5)$, strictly below the
endpoint mean $|m-z|^2+\varphi^2$. One intermediate vertex is
therefore strictly inside, even when both endpoints are on the rim.
