# The first and overlap radii approach one at the inverse-square rate

Eric Vergo and OpenAI GPT-6.3 Astra

Place the two centres at $-1$ and $1$, and let $k=\min(m,n)$. Write $F$ for
the first radius with an infinite orbit in the union and $U$ for the infimum of
the radii giving every seed in the closed overlap an infinite orbit.
For $k\ge110$,

$$
1+\frac{2}{k^2}\le\sec(\pi/k)<F\le U
\le\sqrt{1+\frac{40000}{k^2}}\le1+\frac{20000}{k^2}.
$$

In particular, **both $F-1$ and $U-1$ have order $k^{-2}$** as the two orders
tend to infinity independently. [QuadraticBounds.lean](../../TDCSG/Supercritical/QuadraticBounds.lean)
gives the explicit constants in `quadratic_thresholds` and the asymptotic
statements in `firstRadius_sub_one_isTheta` and `overlapSuperRadius_sub_one_isTheta`.
The estimates are uniform even if one order grows much faster than the other.
They leave the leading constants and the possible gap between $F$ and $U$ open.

## Why the lower endpoint is strict

Assume $k\ge5$ and $r\le\sec(\pi/k)$. Denote the centre with order $k$ by
$c$, the other by $d$, and set $C=\cos(\pi/k)$. A nonidentity power about
$c$ has multiplier $u$ with $|1+u|\le2C$, since the largest real part among
the nonidentity $k$th roots is $\cos(2\pi/k)$.

Suppose an overlap point $x$ returns to the overlap under this power. Write
$z=x-c$, $w=d-c$ and $a=|z|\le r$. The two squared distances to $d$ satisfy

$$
2r^2\ge |z-w|^2+|uz-w|^2
=2a^2+8-2\operatorname{Re}((1+u)z\overline w)
\ge 2a^2+8-8Ca.
$$

The rightmost expression minus $2r^2$ equals
$2(r-a)(4C-r-a)+8(1-Cr)$. Both terms are nonnegative, since
$C\ge3/4$ and $r\le1/C\le2C$. If $a<r$, the first term is strictly positive.
Thus $a=r$ and both distances to $d$ equal $r$. The two points must be corners
of the lens. See [dist_eq_of_lens_return](../../TDCSG/CriticalRadius/RadiusLens.lean).

An infinite orbit would [meet the overlap](../../TDCSG/Supercritical/Domains.lean).
Start there. Take the cycles about $d$ through the seed and the two possible
corners. At each point of those cycles in the overlap, include its cycle about
$c$. This is a finite invariant set. In fact every return from one of the
added cycles to the disk about $d$ is either its starting point or a corner,
already on a cycle about $d$. This proves
[finite_orbit_of_le_secant](../../TDCSG/Supercritical/QuadraticLower.lean),
including the boundary case. Since the [first radius is attained](../../TDCSG/Supercritical/FirstRadius.lean)
for admissible orders, $F>\sec(\pi/k)$. The elementary bound
$\cos(\pi/k)\le1-2/k^2$ gives the displayed inverse-square estimate.

## Reaching the thin rectangle

Suppose $1<r\le2$, $H=r^2-1\ge40000/k^2$, and put $s=\sqrt H$.
Each half-step is at most $s/60$. Choose the farther centre $c$ first, so the
seed $p$ lies at distance $a\in[1,r]$ from $c$. As in the
[two-turn argument](supercritical-large-overlap.md#from-the-overlap-to-a-central-ball),
take $y$ at distance $a$ from $c$ and one from the other centre $d$. A nearest
power about $c$ takes $p$ to $x$ with $|x-y|\le s/30$.

For every $z$ the sum of its two squared distances to the centres is
$2(|z|^2+1)$. Hence $|y|^2=(a^2-1)/2\le H/2$. Since $x,y$ have equal
distance to $c$, writing $t=|x-d|$ gives

$$
|t^2-1|=2\big||x|^2-|y|^2\big|
\le 2|x-y|(|x|+|y|)\le H/9.
$$

The gain comes from $|x|+|y|\le8s/5$. In particular $t\le r$ and the second
turn is active. Also $H\le3$ implies $t\ge4/5$, so $|t-1|\le H/16$.
Aim the second turn directly from $x$ towards zero. The endpoint $z$ satisfies

$$
|z|^2\le(t-1)^2+t(s/60)^2\le H/64.
$$

This gives $|\operatorname{Im}z|\le s/8$. Since $|z-d|=t$ and $d=\pm1$,
we have $2|\operatorname{Re}z|\le |z|^2+|t^2-1|\le H/4$.
The orbit has therefore [reached the rectangle](../../TDCSG/Supercritical/QuadraticEntry.lean)
where [local density](supercritical-quadratic-local.md) gives infinitude.

[QuadraticOverlap.lean](../../TDCSG/Supercritical/QuadraticOverlap.lean)
extends the sufficient range to all $r\ge\sqrt{1+40000/k^2}$ for $k\ge110$
by using [density from radius two](supercritical-large-overlap.md#density-at-radius-two).
No monotonicity assumption on the growing overlap is needed. For example,
$(m,n)=(200,201)$ works at $r=\sqrt2$ itself.
