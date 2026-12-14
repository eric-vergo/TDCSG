# Exact overlap threshold at order eight

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

At $R=\sqrt{12-6\sqrt2}$, every order-eight orbit meeting the closed overlap
is infinite. The necklace obstruction gives the matching lower bound.

## The chord and the target rectangles

Write $s=\sqrt2$, $\tau=s-1$, and $A=1-s/2$. The order-eight suspension
parametrizes the vertical chord
$$
P(u)=A+i\bigl(1-3s/2+(4-2s)u\bigr),\qquad 0\le u<1.
$$
At $F=\sqrt{10-5s}$, its disk words realize the phase map
$u\mapsto \{u+2-s\}$, where braces denote the fractional part. The
numbers $\{u+k(2-s)\}$ for $k\ge0$ are pairwise distinct by
irrationality. Hence every point of the chord has infinite orbit at $F$.

The chord and its images under negation and conjugation contain the
segments at abscissae $\pm A$ with $|y|\le 11/10$. A point at horizontal
distance at most $4/25$ from either segment has infinite orbit at $R$,
since $F+4/25<R$.

## The three strips

If an overlap orbit were finite, its symmetry images would supply a
first-quadrant norm minimum $z=x+iy$ among overlap points. The left disk
gives $x\le R-1<1$. A counterclockwise turn about $1$ preserves its right
distance. If the turn decreases the real coordinate, the squared norm
and left distance decrease as well, so the image would contradict
minimality. Its real coordinate is
$$
1+\frac{s}{2}(x-1)-\frac{s}{2}y.
$$
Consequently $0\le y\le(1-x)\tau$.

Lowercase $a,b$ denote clockwise turns about $-1,1$, and capitals
denote their inverses. Read the words from left to right.

| Initial abscissa | Word | Endpoint |
| --- | --- | --- |
| $0\le x\le 1/5$ | `babbabAB` | $(4-3s-x,\,4-3s-y)$ |
| $1/5\le x\le 2/5$ | empty | $(x,y)$ |
| $2/5\le x\le 1$ | `ab` | $(1-s+y,\,s-1-x)$ |

In each outer strip the first turn starts in the overlap. Every later
disk test pulls back to a convex set under the earlier affine turns.
The exact cyclotomic model verifies those tests at the strip vertices,
including the equality at the upper left tip. The left and right
endpoints lie within the rectangle at $-A$, and the middle strip lies
within the rectangle at $A$. The orbit is therefore infinite in each
case, contradicting the assumed finite orbit.

The half-angle identities give
$\operatorname{necklaceRadius}(8)=\sqrt{12-6s}$. The necklace obstruction
and the cover together identify this value with the overlap threshold.
The ray of universal overlap infinitude includes the endpoint, and the
closed-union threshold is $2$.

The chord argument is formalized in
`TDCSG/Supercritical/EightCoverChord.lean`, the exact rotational checks in
`TDCSG/Supercritical/EightCoverWords.lean`, and the threshold comparison in
`TDCSG/Supercritical/EightCoverExact.lean`.
