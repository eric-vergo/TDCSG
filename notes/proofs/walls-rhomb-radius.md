# Covering every point by a nearby vertex

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Write $\tau=\varphi-1$. In every tiling by the detected unit rhombs, each
point lies within $\tau$ of a vertex. The [upper bound](../../TDCSG/Walls/RhombRadius.lean)
applies in particular to every generic four-window tiling and to both
one-sided limits.

## The two triangles

Choose an acute corner of the rhomb as origin and let $u,v$ be its two
unit edges. The dot product $d=\operatorname{Re}(u\bar v)$ equals
$\tau/2$ or $\varphi/2$ by the fivefold directions. The shorter diagonal
splits the rhomb into two congruent triangles. In coordinates $au+bv$
with $a,b\in[0,1]$, the first triangle has $a+b\le1$ and the other
is its reflection through the rhomb centre.

The circumcentre of $0,u,v$ is $c=(u+v)/(2+2d)$. Expanding the three
squared distances gives the common value
$$
|c|^2=|u-c|^2=|v-c|^2=\frac1{2+2d}\le\frac1{1+\varphi}=\tau^2.
$$
Equality holds for the thick rhomb, where $d=\tau/2$.

## From circumradius to nearest vertex

If a point $x$ of the triangle were farther than $\tau$ from all its
vertices $p$, we would have $|x-p|^2>|c-p|^2$ for each of them.
After cancellation this is a strict affine inequality in $p$. It must
then hold throughout their convex hull, including at $p=x$, which would
give $0>|c-x|^2$. Reflecting the argument covers the second triangle.
