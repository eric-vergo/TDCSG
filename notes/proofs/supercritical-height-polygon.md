# A polygon side gives two exact thresholds

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Take closed disks of common radius centred at $-1$ and $1$. If
$3\le m\le6$ and $n\ge20$, in either order the thresholds for universal
infinitude on the overlap and on the union are

$$
U=T=R=4\sin(\pi/m).
$$

These thresholds include equality. For the four small orders in turn,
the radii are $2\sqrt3$, $2\sqrt2$, $4\sin(\pi/5)$ and $2$.
The [Lean theorems](../../TDCSG/Supercritical/PolygonHeight.lean)
are `polygon_thresholds_left` and `polygon_thresholds_right` in
`TDCSG.Supercritical`. Left and right indicate the location of the
smaller order.

## The lower bound

Let $c$ be the order-$m$ centre and $d$ the order-$n$ centre.
The images of $d$ under full turns about $c$ form a regular polygon
of circumradius two. Every vertex other than $d$ is at least $R$
from $d$. Indeed, for an $m$th root $u\ne1$,

$$
|c+u(d-c)-d|^2=4|u-1|^2
=8(1-\operatorname{Re}u)\ge8(1-\cos(2\pi/m))=R^2.
$$

Below $R$ the disk turn at $d$ fixes all vertices, and the turn at $c$
preserves the polygon. Thus the orbit of $d$ is finite. This lower
bound for $T$ works separately for each order of any admissible pair.
[Polygon obstruction](../../TDCSG/Supercritical/PolygonHeightLower.lean)

## A pair of switches at contact

Use [oriented charts and the conjugate height](supercritical-height-mixed.md),
starting at the order-$n$ centre. Put $\beta=\pi/m$ and
$q=\exp(2i\beta)$. Take three consecutive choices of $e$, centred on
the nearest direction to an offset $\pi/3-\beta$ from the coordinate
$z$. Write $s=|z|\le R$. The angle $\delta$ is specified by
$e\bar z=s\exp(i\delta)$, which also allows $z=0$. For all three choices,

$$
|\delta-(\pi/3-\beta)|\le3\pi/n\le27^\circ,
\qquad |\delta|\le57^\circ,
\qquad 33^\circ\le\alpha=\delta+\beta\le87^\circ.
$$

Use $f=eq$ for the second switch. The [angle estimates](../../TDCSG/Supercritical/PolygonHeightAngles.lean)
give $\cos\delta\ge0.52$, $\sin\alpha\ge0.52$ and
$\cos\alpha\ge0.04$. Since $R\ge2$ and $0\le s\le R$,

$$
\begin{aligned}
 |2e-z|^2 &=4+s^2-4s\cos\delta\le R^2-0.08s,\\
 |z+2e(q-1)|^2 &=s^2+R^2-2sR\sin\alpha\le R^2-0.08s.
\end{aligned}
$$

For the first estimate use
$R^2-4-s^2+2s=(R-s)(R+s-2)+2R-4\ge0$.
For the second use $2R\sin\alpha\ge R+0.08$.
Completing the square gives a final distance at least
$R\cos\alpha\ge0.08$.

The three possibilities for $e^k(q^k-1)$ give a strictly positive
real part for at least one choice. Both turns are legal. Hence no finite
orbit enters the closed order-$n$ disk at radius $R$. In particular
$U\le R$. The [threshold identity](../../TDCSG/Supercritical/OverlapMono.lean)
$T=\max(2,U)$ and the equality $U=T$ when one order is at most six
give the result.

## Noncentral seeds below contact

For $0<s_0<R$ in the order-$n$ chart take

$$
t=\min(s_0,0.05),\qquad
r=\max\bigl(s_0,\sqrt{R^2-0.08t}\bigr)<R.
$$

At any distance $s\in[t,r]$ both new distances are at most $r$, and the
second is at least $t$. The same maximum argument on this annulus
gives an infinite orbit at radius $r$. This is
`PolygonHeight.exists_infinite_lt`. Its radius depends on the seed.
It does not settle density at contact or classify strict orbits.
