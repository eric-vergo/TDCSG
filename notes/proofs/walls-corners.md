# Recognizing a tile from its corners

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For a generic shift, [a rhomb is present](../../TDCSG/Walls/PentagridCorners.lean)
precisely when all four points $z,z+d_i,z+d_j,z+d_i+d_j$ occur in the
four-window set, with $i\ne j$. Here $d_i,d_j$ are fifth roots of unity.
The [crossing formula](walls-rhomb.md) gives one direction. The converse
uses the open cells of the [pentagrid](walls-pentagrid.md).

## From four labels to one crossing

Equal physical projections imply equal weights modulo five. Indeed, if
$P(d)=0$, then $5d$ and $\operatorname{weight}(d)\mathbf1$ agree in
weight and projection, hence are equal. An edge between projected labels
$a,b$ with $P(b)=P(a)+d_i$ therefore satisfies
$\operatorname{weight}(b)\equiv\operatorname{weight}(a)+1\bmod5$.
Both cell weights are between one and four, so this congruence is an
equality. Injectivity at fixed weight gives $b=a+e_i$.

The four open cells thus have labels $a,a+e_i,a+e_j,a+e_i+e_j$.
Join witnesses for the first two cells by a line segment. The $i$th
height crosses $a_i$, and all other heights stay strictly inside their
common strips by affinity. Do the same with the last two cells. Join
the resulting points. On this segment the $i$th height stays at $a_i$,
the $j$th crosses $a_j$, and all remaining heights stay strictly within
their strips. This crossing has exactly the required four labels.

## No extra point on or inside the rhomb

Suppose $y=P(a)$ arises from an open cell at $t$ and lies in the dual
cell at $x$. For the [grid potential](../../TDCSG/Walls/PentagridPotential.lean)
the supporting plane with slope $y$ at $t$ gives a lower bound at $x$.
Conversely all generating slopes at $x$ give lower bounds at $t$, and
the same holds for their convex combination $y$. The two inequalities
force equality. The supporting plane of $a$ is therefore exact at $x$,
so $a$ is one of the closed-strip labels there. At a crossing those
labels give precisely the four corners.
