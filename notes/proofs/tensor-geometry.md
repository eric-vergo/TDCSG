# The hexagon and the stadium

Eric Vergo and OpenAI GPT-6.3 Astra

At the fivefold necklace radius $S=2\sqrt{4-\sqrt5}$, let
$Q=i\tan(\pi/5)$ be the upper lens corner. The [three weights](../../TDCSG/Tensor/Perimeter.lean)
are suprema over finite samples of a single orbit. A sample contributes
half the integral of its directional width over $[0,\pi]$. The empty
sample contributes zero, harmless for every nonempty orbit.

The theorem [five_weights](../../TDCSG/Tensor/Hexagon.lean) gives

$$
W_{\rm strict}(Q)=5-\sqrt5+4\tan(\pi/5),
\qquad W_{\rm closed}(Q)=W_{\rm hull}(Q)=2+\pi S.
$$

## Strict motion

The [strict orbit](../../TDCSG/Continuation/Five.lean) consists of the
two pentagons. Write $a=(5-\sqrt5)/2$, $b=2\sin(\pi/5)$ and
$c=\sqrt5-a$. The [rotation formulas](../../TDCSG/Tensor/HexagonVertices.lean)
give the projections of $\pm Q$, $\pm\sqrt5$ and all four points
$\pm a\pm ib$. The two corners cannot increase the largest projection,
since $\tan(\pi/5)\le b$. Central symmetry doubles that largest
projection to give the width.

For $x=\cos t$ and $y=\sin t$ the [width identity](../../TDCSG/Tensor/HexagonWidth.lean)
is

$$
2\max(\sqrt5|x|,a|x|+b|y|)=2a|x|+|cx+by|+|cx-by|.
$$

Indeed $|u+v|+|u-v|=2\max(|u|,|v|)$. The [absolute projection integral](../../TDCSG/Tensor/CutWidth.lean)
of a segment is twice its length. Each sloping edge vector
$c\pm ib$ has length $2\tan(\pi/5)$, giving the claimed value.
Monotonicity of width ensures that the full finite orbit attains the
supremum.

## Closed motion and analytic extension

The union of the two closed disks has width $2S+2|\cos t|$.
Its extreme projections come from moving a distance $S$ along the axis
from the appropriate centers. If the orbit is dense in the union, balls
of radius $\epsilon$ centered on orbit points cover the union.
[Compactness](../../TDCSG/Tensor/StadiumWidth.lean) gives a finite
subcover. The sample of centers loses at most $2\epsilon$ in every
width since a projection changes by at most the distance moved.
Integrating gives a loss of at most $\pi\epsilon$ in the sample
weight. Taking the supremum therefore gives $2+\pi S$.

[Closed density](../../TDCSG/Supercritical/FiveEndpoint.lean) supplies
the first application. For the [analytic hull](../../TDCSG/Tensor/Stadium.lean),
the two exit letters have interior endpoints, so the hull admits both.
The exit then has a [dense strict orbit](../../TDCSG/Continuation/FiveExit.lean),
all of which belongs to the hull orbit by composition. Conversely every
nonidentity hull motion ends inside the open union. These inclusions
give the same closure and hence the same supremum.
