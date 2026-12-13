# Separation and periods of the recovered point sets

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Every generic four-window set and both one-sided limits are Delone
and Meyer. They contain no infinite arithmetic progression with
nonzero step. In particular, none has a nonzero translation period.
See [the point-set theorems](../../TDCSG/Walls/PenrosePeriods.lean).

## One bounded lift for the four weights

A point $z=P(a)$ selected by a generic shift $u$ has $I(a)+u$ in
the projection of the unit cube, so $\|I(a)\|\le5+\|u\|$. Put
$b=5a-\operatorname{weight}(a)\mathbf1$. Then $b$ has weight zero,
$P(b)=5z$ and $\|I(b)\|\le5(5+\|u\|)$, because the constant label
vanishes under both projections.

For a point of a one-sided limit, take a sufficiently small generic
shift of the required sign and norm at most one. The same construction
gives $\|I(b)\|\le30$. The shift used here can depend on the point.
The bound applies to the whole set.

## The consequences

Coverage by [the detected tiling](walls-tiling.md) places a base
vertex within distance two of any point of the plane. The bounded
weight-zero lifts above give uniform separation by the
[projection estimate](../../TDCSG/Walls/ModelSet.lean). Differences
of lifts have at most twice the internal bound, so the difference set
is uniformly discrete too. Together these give the Delone and Meyer
properties.

If $x+nt$ belongs to the point set for every integer $n\ge0$, subtract
the lift of $5x$ from the lift of $5(x+nt)$. The result has weight
zero and physical projection $5nt$. By injectivity at fixed weight,
it equals $n$ times the corresponding difference at $n=1$. A uniform
bound on its internal norm forces the internal projection of that
first difference to vanish. Internal projection is also injective at
weight zero, so $5t=0$. Any translation period would generate such a
progression from every vertex.
