# The exact overlap threshold at order ten

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For centers at $-1,1$, let $U_n$ and $T_n$ denote the radii for universal
infinitude on the closed overlap and closed union at equal orders $n$.
Write $\varphi=(1+\sqrt5)/2$. Then
$$
 U_{10}=R=\sqrt{34-14\sqrt5},\qquad T_{10}=2,\qquad
 \varphi U_{10}=2\sqrt{4-\sqrt5}=T_5.
$$
The closed overlap is nonempty and all its seeds have infinite orbit
exactly for $r\ge R$.
The [three-polygon trap](../../TDCSG/Supercritical/PolygonTrap.lean)
gives the lower bound and shows that necklace contact occurs strictly earlier.
The decisive upper bound comes from thirteen triangles mapped into neighborhoods
of the critical chord and its reflection.

## Infinite orbits along the chord

Set $F_{10}=\sqrt{4-\varphi}$ and $u=\exp(4\pi i/5)$. The
[tenfold return words](critical-radius-n10.md) at radius $F_{10}$ send
$s u$ to $s' u$ with $s'$ obtained by adding $2\varphi-2$ modulo
$2\sqrt5$ in $[-\sqrt5,\sqrt5)$. With $s=(2x-1)\sqrt5$, the return is
addition of $1/(\varphi+2)$ modulo one. The increment is irrational,
and distinct phases in $[0,1)$ give distinct points. Every interior point
of the chord therefore has infinite orbit.

Take $d=u$ for negative slope and $d=\bar u$ for positive slope. The
closed rectangle with axis $d$ is
$$
 \left\{z \mathrel{\Big|} |\operatorname{Re}(z\bar d)|\le447/200,\quad
 |\operatorname{Im}(z\bar d)|\le19/200\right\}.
$$
The orthogonal projection of $z$ onto this axis has parameter of absolute
value at most $447/200<\sqrt5$. Conjugation preserves infinitude. Moving
a seed by distance $\delta$ and increasing the radius by $\delta$ preserves
infinitude as well. Here $F_{10}<1.544$ and $1.64<R$, so $F_{10}+19/200<R$.
Every point of either rectangle has infinite orbit at $R$.

## Why the sector suffices

Suppose an orbit meeting the overlap were finite. Negation and conjugation
allow a minimum of the norm among the overlap points of the symmetrized
orbit to be chosen in the first quadrant. Write it as $x+iy$.
The left disk gives $x\le R-1<7/10$. A counterclockwise turn about $1$
has real coordinate
$$
 x'=1+(x-1)\cos(\pi/5)-y\sin(\pi/5).
$$
A decrease of this coordinate would decrease both the distance to $-1$
and the norm, since the distance to $1$ is unchanged. Hence $x'\ge x$,
or $y\le(1-x)t$ where $t=\sin(\pi/5)(5-\sqrt5)/5=\tan(\pi/10)$.

Put $b=\sqrt5-2$ and $w=7/10$. Use the six vertices
$$
 A=(0,0),\quad B=(b,0),\quad C=(w,0),\quad
 D=(w,(1-w)t),\quad E=(0,t),\quad F=(b,(1-b)t).
$$
Cut along $BF$, $BE$ and $BD$.
Join the three edge midpoints in each triangle except $BCD$.

## Certificate

Read each word from left to right. Lowercase $a,b$ turn clockwise about
$-1,1$ respectively. Capitals denote inverse turns. The sign gives the
slope of the target axis. The last column records the positions, counting
from one, where a disk test after the first letter holds with equality
at $B$.

| Triangle | Part | Word | Slope | Ties at $B$ |
| --- | --- | --- | --- | --- |
| $ABE$ | at $A$ | `ABBAb` | $+$ | — |
| $ABE$ | at $B$ | `abABBAABabABa` | $+$ | 6, 7 |
| $ABE$ | at $E$ | `ABBAb` | $+$ | — |
| $ABE$ | central | `ABBAb` | $+$ | — |
| $BEF$ | at $B$ | `baabbaBAABa` | $+$ | 4, 5 |
| $BEF$ | at $E$ | `abbaabA` | $-$ | — |
| $BEF$ | at $F$ | `abbaabA` | $-$ | — |
| $BEF$ | central | `abbaabA` | $-$ | — |
| $BCD$ | whole | `abbaBAABBAbaabA` | $-$ | 8, 9 |
| $BDF$ | at $B$ | `BabbaBAbaabbaBAABa` | $+$ | 3, 4 |
| $BDF$ | at $D$ | `ABa` | $+$ | — |
| $BDF$ | at $F$ | `abABBAbABBAABBAbABBAbaabA` | $-$ | — |
| $BDF$ | central | `ABa` | $+$ | — |

The first test follows from overlap membership of the actual seed.
The remaining disk tests and the endpoint rectangle pull back to convex
sets under affine rotations. Checking them on the three vertices suffices
even if a vertex fails the initial disk test. The 39 vertex checks include
333 disk tests after the first letters. All eight ties occur at $B$ and
are legal for the closed action.

The exact model uses $\zeta=\exp(2\pi i/5)$ and represents each coarse
vertex by a numerator in $\mathbb Z[\zeta]$ divided by 50. In particular
$(3-\varphi)(u-\bar u)=5it$. Midpoint numerators use denominator 100.
The scaled squared disk radius is $10^4R^2=480000-280000\varphi$.
At a final point $z$ set $v=100z\bar d$. The rectangle tests become
$|v+\bar v|\le447$ and $|v-\bar v|\le19$. The same exact quadratic
sign test handles all three inequalities.

Thus the assumed finite orbit reaches an infinite orbit. The overlap
threshold follows by persistence. Since $R<2$ the identity
$T_n=\max(2,U_n)$ gives $T_{10}=2$. Squaring and using $\varphi^2=\varphi+1$
gives $\varphi^2R^2=4(4-\sqrt5)$, proving the scale relation with order five.
This identity concerns threshold values alone. A correspondence between
the legal words at the two orders would require separate checks of
intermediate disk tests.

## Three distinct thresholds at orders eight, ten and twelve

Let $F_n$ be the first radius with an infinite orbit. Each row satisfies
$F_n<U_n<2=T_n$.

| $n$ | $F_n$ | $U_n$ |
| --- | --- | --- |
| [8](supercritical-eight-cover.md) | $\sqrt{10-5\sqrt2}$ | $\sqrt{12-6\sqrt2}$ |
| 10 | $\sqrt{4-\varphi}$ | $\sqrt{34-14\sqrt5}$ |
| [12](supercritical-twelve-cover.md) | $\sqrt{40-22\sqrt3}$ | $\sqrt{44-24\sqrt3}$ |

The first and overlap radii are algebraic over $\mathbb Q$ by their
radical formulas. For any admissible pair of orders, algebraicity of the
overlap radius passes to the union radius by taking the maximum with two.
The infima for existence of a dense orbit and for density of all orbits
on the closed union both equal the union radius. This proves algebraicity
of all five values in every row. Density at radius two is a separate question.

## Lean files

- [TenCoverChord](../../TDCSG/Supercritical/TenCoverChord.lean) proves infinitude on the chord and both closed rectangles.
- [TenCoverArithmetic](../../TDCSG/Supercritical/TenCoverArithmetic.lean) proves the integer tests sound.
- [TenCover](../../TDCSG/Supercritical/TenCover.lean) checks every triangle and rules out a finite minimum.
- [TenCoverExact](../../TDCSG/Supercritical/TenCoverExact.lean) combines the bounds and proves the scale identity.
- [SmallOrderAlgebraicity](../../TDCSG/Supercritical/SmallOrderAlgebraicity.lean) proves the strict inequalities, identifies the density infima and establishes algebraicity.
