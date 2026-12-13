# Shared faces of dual cells

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Write $D(x)$ for the dual cell at a grid point $x$ and $A(x)$ for the
labels incident to it. For every internal shift, including singular ones,
the [intersection formula](../../TDCSG/Walls/PentagridFaces.lean) is
$$
D(x)\cap D(x')=\operatorname{conv}\{P(a):a\in A(x)\cap A(x')\}.
$$

Let $F$ be the [grid potential](walls-potential.md), set
$r=F(x')-F(x)$ and write $L(y)=\operatorname{Re}((x'-x)\overline y)$.
Then $L\le r$ on $D(x)$ and $L\ge r$ on $D(x')$. For $a\in A(x)$,
equality at $P(a)$ is equivalent to $a\in A(x')$.

Let $S$ be the convex hull on the right. The region consisting of the
open half-plane $L<r$ together with $S$ is convex. Indeed, a convex
combination attaining equality must give zero weight to every point of
strict inequality. This region contains every generator of $D(x)$, so
its intersection with $L=r$ contains every common dual point. The reverse
inclusion follows immediately from convexity of both cells.

## The possible intersections

Suppose $x\ne x'$. If two shared labels differ at coordinate $i$, their
two unit strips meet at the same integer height at $x$ and $x'$. Two
such distinct coordinates would determine both grid points uniquely,
because no two pentagon radii are parallel. Thus all shared labels agree
off one coordinate. At the remaining coordinate only two successive
integers are possible. The intersection is empty, a common vertex, or
the entire segment from $P(a)$ to $P(a)+\zeta^i$.
