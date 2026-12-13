# Descent at the polygon contact radius

Eric Vergo and OpenAI GPT-6.3 Astra

Take equal orders $n\ge25$. Write $\theta=2\pi/n$ and set

$$
b=2\sin(\theta/2),\quad s=b^2,\quad
u=e^{-i\theta}=a-it,\quad \tau=\tan(\theta/2),\quad
\sigma=\cos(2\theta).
$$

Assume $b\le1/100$, which holds for every $n\ge629$ by
$2\sin(\pi/n)<2\pi/n$. The polygon contact radius $r$ satisfies
$r^2=1+4s+\tau^2$. We have $a=1-s/2$, $t\tau=s/2$,
$a\ge99/100$, $0<t\le1/100$ and $9/10\le\sigma\le1$.

Let $p=x+iy$ be a point of least norm among the points of its orbit in the
closed overlap. Assume $x,y\ge0$. The
[geometric theorem](../../TDCSG/Supercritical/SharpOverlapGeometry.lean#L338)
proves $|p|\le3s/4$. It only requires a minimum to exist. A finite orbit
meeting the overlap has such a minimum, and negation and conjugation carry
it to a first-quadrant minimum of a possibly different orbit.

## Two pairs of turns

Let $Q$ apply a clockwise turn on the left and then a clockwise turn on the
right. Let $P$ use the same centers in the same order, both counterclockwise.
The unrestricted formulas are

$$
Q(z)=u^2z-su,\qquad P(z)=\bar u^2z-s\bar u.
$$

Indeed $(u-1)^2=-su$. If the start and end of a pair are in the overlap,
the first turn starts in its disk, and the second starts at the same
distance from its own center as its endpoint. Thus
[both turns are legal](../../TDCSG/Supercritical/SharpOverlapGeometry.lean#L149),
including at a rim. In particular the point between these turns need only
be in the second disk. Direct expansion gives

$$
\operatorname{Re}Q(p)=\sigma x+2at y-sa,
\qquad |Q(p)|^2=|p|^2+s^2-2s(ax+ty).
$$

## Restricting the minimum

A [counterclockwise turn about the right center](../../TDCSG/Supercritical/SharpOverlapGeometry.lean#L194)
changes the real part to $1+a(x-1)-ty$. If $y>\tau$, this is strictly
less than $x$. The distance to the right center stays fixed, so the norm
and the distance to the left center both decrease. This contradicts
minimality. Hence $y\le\tau$.

Now [suppose $x>3s/5$](../../TDCSG/Supercritical/SharpOverlapGeometry.lean#L234).
Then $ax>s/2$, so $|Q(p)|<|p|$. Since $0\le y\le\tau$,
$\operatorname{Re}Q(p)\le x$. Also $1+\sigma=2a^2$ gives
$\operatorname{Re}Q(p)\ge-x$. Thus both squared distances at $Q(p)$ are
at most $1+|p|^2+2x\le r^2$. This legal pair contradicts minimality.
We conclude that $0\le x\le3s/5$.

## An exact vertical step

If $y>2st$, put $z=p-4ist$. Then $|z|<|p|$, and $z$ still lies in the
overlap since its real part is unchanged. The two compositions satisfy

$$
P(Q(p))=p-2s\bar u=z-2su=Q(P(z)).
$$

This common endpoint gives a legal path from $p$ to $z$ by following the
first composition and reversing the second, provided that the three other
pair endpoints belong to the overlap. Here are the two required checks.

1. **The intermediate endpoints $Q(p)$ and $P(z)$.**
   For $v=x+iv_2$ with $|v_2|\le\tau$, the pair formulas give
   $\sigma x-2sa\le\operatorname{Re}Q(v)\le x$ and
   $|Q(v)|^2\le x^2+\tau^2+2s^2$.
   For the left disk use $x^2+2s^2+2x\le4s$. For the right disk use
   $x^2-2\sigma x\le0$ and $2s^2+4sa=4s$.
   This [checks both disks](../../TDCSG/Supercritical/SharpOverlapGeometry.lean#L254)
   for $v=p$ and $v=\bar z$, since $|y-4st|\le y\le\tau$.
   Conjugate the latter to obtain the claim for $P(z)$.

2. **The common endpoint $w=p-2s\bar u$.**
   Its real part is $x-2sa\le0$ and its imaginary part is $y-2st>0$.
   The right center is farther away. Its squared distance is at most
   $$(1+2sa)^2+(\tau-2st)^2=1+4s+\tau^2=r^2.$$
   This [bound is sharp](../../TDCSG/Supercritical/SharpOverlapGeometry.lean#L278)
   at $x=0$, $y=\tau$. The closed boundary is essential to this step.

The [vertical step](../../TDCSG/Supercritical/SharpOverlapGeometry.lean#L301)
would reach a point of smaller norm, so $y\le2st$. Finally
$|p|\le x+y\le3s/5+2st\le3s/4$.

This is a geometric entry theorem. Deducing universal infinitude on the
overlap uses an infinite-orbit result for the small central disk.
The [exact threshold proof](supercritical-sharp-overlap.md) supplies
it by transferring the infinite orbit of zero at the four-block bound.
