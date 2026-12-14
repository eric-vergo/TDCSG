# Placing a pair across the left rim

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

At order ten let $\eta=e^{2\pi i/10}$. Take $r\ge40$ and a nonzero
half-difference $v$ with $2|v|\le r+2$, as supplied by
[initialization](walls-pair-frame.md). The theorem
[PairFrame.exists_pair_rim](../../TDCSG/Walls/PairRim.lean) chooses
a rotation $u=\eta^i$, midpoint $m$ and natural number $k$.
Set
$$
x=m+uv,\qquad y=m-uv,\qquad z=-1+\eta^9(y+1),\qquad
X=x-4k,\qquad Z=z-4k .
$$
The following inequalities all hold strictly.
$$
\begin{aligned}
|m-1|&<r-|v|,\\
|y+1|&<r<|x+1|,\\
|x-1|&<r,\qquad |z-1|<r,\\
\left|\frac{X+Z}{2}-1\right|+\left|\frac{X-Z}{2}\right|&<r-2.
\end{aligned}
$$
Consequently the left turn moves only the second site, both endpoints
pass the right-disk tests for the [common translation](../../TDCSG/Walls/PairShift.lean),
and the translated pair has room for a further joint correction.
Strictness allows a sufficiently small initial perturbation. Its size
can depend on $v$.

## Choosing the direction and midpoint

Use [decagonal rounding](../../TDCSG/Supercritical/GoldenDeflationSteps.lean)
on $-\bar v$ with step length one. Expanding the squared distance gives
$\operatorname{Re}(uv)\ge0.95|v|$. Thus $a=uv/|v|$ has real part at
least $0.95$ and $|\operatorname{Im}a|\le0.32$. Since
$\operatorname{Re}\eta\ge0.8$ and $|\operatorname{Im}\eta|\le0.6$,
the fixed clockwise direction $b=\eta^9a$ has real part at least $0.55$.

Choose $\delta=\min(|v|,0.05)$ and write $s=r+\delta$, $t=s-2|v|$.
Then $s>r$ and $-2\le t<r$. Put $m=-1+(s-|v|)a$. This gives
$x=-1+sa$, $y=-1+ta$ and $z=-1+tb$. The signed parameter $t$ may be
negative at the largest separations.

For $R\ge10$, a unit direction $w$ with $\operatorname{Re}w\ge0.55$
and $-2\le l\le R+0.05$ satisfy $|lw-2|<R$. When $l\le0$ the
distance is at most four. Otherwise its square is at most
$l^2+4-2.2l\le(R-2.15)(R+0.05)+4<R^2$.
Apply this at $R=r-|v|$ for the midpoint and at $R=r$ for $x,z$.

## After the translation

Choose $k=\lfloor3r/16\rfloor$ and set $H=4k+2$. Then
$0.70r\le H\le0.80r$ because $|H-0.75r|\le2$. The identity
$$
|lw-H|^2=l^2+H^2-2lH\operatorname{Re}w
$$
for real $l$ and unit $w$ gives
$|X-1|^2\le(r+0.05)^2-1.9rH+H^2$.

* If $0\le t<r$, then $t^2-1.1Ht\le r(r-1.1H)$ because
  $r-1.1H\ge0$. Hence $|Z-1|^2\le r^2-1.1Hr+H^2$.
* If $-2\le t\le0$, use $|Z-1|\le H+2$.

Now $2H^2\le3rH-1.12r^2$ since $(H-0.70r)(H-0.80r)\le0$.
The sum $|X-1|^2+|Z-1|^2$ is at most $0.88r^2+0.1r+0.0025$
in the first case and $0.76r^2+3.3r+4.0025$ in the second.
Both are below $(0.949r)^2$ throughout the stated range.
The [parallelogram bound](../../TDCSG/Walls/PairFrame.lean) therefore
bounds the sum of the midpoint distance and half-separation by
$0.949r<r-2$. The radius bound is sufficient. Its optimal value is open.
