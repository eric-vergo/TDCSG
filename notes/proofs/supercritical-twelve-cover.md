# Upper overlap threshold at order twelve

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

At $R=\sqrt{44-24\sqrt3}$, every order-twelve orbit meeting the closed
overlap is infinite. Together with the polygon trap lower bound, this
gives $\operatorname{overlapSuperRadius}(12,12)=R$.

## Reduction to a sector

Negation exchanges the two equal disks, and conjugation reverses both
generators. If an orbit meeting the overlap is finite, the union of its four
symmetry images is finite. Take a point of minimum norm in the overlap
of this union and reflect it into the first quadrant. The point $z=x+iy$
still has finite orbit and minimizes the norm among the overlap points in
its orbit.

The left disk gives $x\le R-1<3/5$. A counterclockwise turn about $1$
gives
$$
x'=1+\frac{\sqrt3}{2}(x-1)-\frac y2.
$$
The turn preserves the squared distance to $1$. For any $v$, the
identities
$$
|v+1|^2=|v-1|^2+4\operatorname{Re}v,\qquad
|v|^2=|v-1|^2+2\operatorname{Re}v-1
$$
show that $x'<x$ would keep the image in the overlap and decrease its norm.
Thus $x'\ge x$, or $y\le(1-x)t$ for $t=2-\sqrt3$.

## Triangle cover

Set $b=2\sqrt3-3$. The vertices are
$$
 A=(0,0),\quad B=(b,0),\quad C=(3/5,0),\quad
 D=(3/5,2t/5),\quad E=(0,t),\quad F=(b,(1-b)t).
$$
The cut $x=b$ divides the sector. The diagonals $BE$ and $BD$
give four triangles $ABE,BEF,BCD,BDF$. Divide $ABE$ and $BEF$
into four each using their edge midpoints.

A word is read from left to right. Lowercase $a,b$ are clockwise turns
about $-1,1$ respectively, and capitals denote their inverses. The
target signs multiply the two coordinates of $p^*=(t,-2t)$.

| Triangle | Part | Word | Signs |
| --- | --- | --- | --- |
| $ABE$ | at $A$ | `b` | $+,-$ |
| $ABE$ | at $B$ | `ABABAbaBB` | $+,+$ |
| $ABE$ | at $E$ | `babABaa` | $-,+$ |
| $ABE$ | central | `b` | $+,-$ |
| $BEF$ | at $B$ | `ABaBAbABaa` | $-,+$ |
| $BEF$ | at $E$ | `babABaa` | $-,+$ |
| $BEF$ | at $F$ | `a` | $+,+$ |
| $BEF$ | central | `a` | $+,+$ |
| $BCD$ | whole | `ababAbaBB` | $+,+$ |
| $BDF$ | whole | `ababAbaBB` | $+,+$ |

The first turn is legal at the overlap point. Each remaining disk test
and the final target-ball test is the preimage of a closed ball under a
composition of affine rotations, so it suffices to check the vertices.
The exact cyclotomic model uses a common denominator ten. Its disk tests
compare squared distances with $R^2=44-24\sqrt3$. The final test checks
a distance of at most $179/1000$ from the indicated target. The Lean
kernel checks all three vertices for each row.

## Infinitude

The orbit of $p^*$ is infinite at $r_0=\sqrt{40-22\sqrt3}$, as are the
orbits of its symmetry images. Increasing the radius by the distance
between seeds transports infinitude. The inequalities
$r_0<1.378$ and $1.558<R$ imply $r_0+179/1000<R$. Thus the endpoint
of the word has infinite orbit at $R$, contradicting the finite orbit
of the starting point.

Lean formalizes the sector reduction and convexity of word domains in
`TDCSG/Supercritical/OverlapSector.lean`, the exact vertex checks in
`TDCSG/Supercritical/TwelveCoverArithmetic.lean`, and the cover and
upper bound in `TDCSG/Supercritical/TwelveCover.lean`. The exact
thresholds for the overlap and the union are in
`TDCSG/Supercritical/TwelveCoverExact.lean`.
