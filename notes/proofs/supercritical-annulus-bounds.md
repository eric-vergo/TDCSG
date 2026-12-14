# Transferring points and lines between two annuli

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $|b-c|=2$, let $s$ be the radius, and let the order of the turn
at $c$ be $n$. Set $\alpha=\pi/n$, $\theta=2\alpha$ and
$\lambda=e^{-i\theta}$. The [bounds](../../TDCSG/Supercritical/AnnulusBounds.lean)
hold in the following ranges.

| Order | Radius $s$ | Inner radius $a$ | Intermediate radius $K$ |
| --- | --- | --- | --- |
| Eight | $\sqrt{12-6\sqrt2}\le s\le2$ | $0.15$ | $1.70$ |
| Twelve | $\sqrt{44-24\sqrt3}\le s\le2$ | $0.465$ | $1.50$ |
| Every $n\ge7$ | $s=2$ | $0<a\le\min(0.01,\sin\alpha)$ | $1.78$ |

All rows satisfy $0<a<1<K<s\cos\alpha$. In the last row two
different orders can use the same $a$ by taking the minimum of their
bounds. The first two lower endpoints are the respective overlap
thresholds. These inclusions concern the geometric transfers. A
density proof requires further hypotheses on orbit closures.

## Moving a point

Write $d=|x-c|$. The [point lemmas](../../TDCSG/Supercritical/AnnulusTurn.lean)
use powers sending $x$ to $y=c+\lambda^j(x-c)$.

* For $a\le d\le s$, use a nearest direction to $b-c$. Then
  $|y-b|^2\le d^2+4-4d\cos\alpha<s^2$. Check the convex quadratic
  at $d=a,s$. At the second endpoint use $s\cos\alpha>1$.
* For $K\le d\le s$, take the farther of the two adjacent powers
  bracketing $b-c$. Its absolute residual angle is between $\alpha$
  and $\theta$. The lower distance bound follows by completing
  the square, giving $|y-b|\ge2\sin\alpha>a$. The upper bound
  $|y-b|^2\le d^2+4-4d\cos\theta<K^2$ follows by checking $K,2$.

The output inequalities are strict even when the input is on a rim.
The actual closed-disk convention permits the turn there.

## Moving a line

Given a unit complex number $w$ and $|d|\le a$, write the line as
$c+w(t+id)$. At $t=1.48$ it lies strictly between radii $a,s$
about $c$, since $a<1.48$ and $1.48^2+a^2<s^2$.
Choose [adjacent powers](../../TDCSG/Supercritical/AnnulusAngles.lean)
bracketing the direction of $b-c$. Their residual angles are
$\delta$ and $\delta-\theta$, with $0\le\delta\le\theta$.
For a chosen angle $\gamma$, set $u=\lambda^jw$ and $y=c+u(1.48+id)$.
Then
$$
(y-b)\bar u=(1.48-2\cos\gamma)+i(d+2\sin\gamma).
$$
The signed offsets differ by
$2(\sin\delta+\sin(\theta-\delta))\ge2\sin\theta>2a$.
Thus one has absolute value $D>a$. Both satisfy
$D\le a+2\sin\theta<K$. Since $|1.48-2\cos\gamma|\le0.52$,
$$
a^2<D^2\le|y-b|^2\le(a+2\sin\theta)^2+0.52^2<s^2.
$$
The [line transfer](../../TDCSG/Supercritical/AnnulusTransfer.lean)
therefore puts this sample point into the other open annulus and
gives the whole rotated line an intermediate offset from $b$.
