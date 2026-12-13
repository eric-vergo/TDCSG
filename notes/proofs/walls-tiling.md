# From observed points to a tiling

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For a point set $S$, keep each closed unit rhomb spanned by two distinct
fifth-root directions whose four corners all belong to $S$.
The [tiling theorem](../../TDCSG/Walls/PentagridTiling.lean) applies
this same rule to every generic four-window set and to both one-sided
limits recovered from [four consecutive observations](walls-observer-penrose.md).

The selected tiles cover the plane. Their vertices are exactly $S$, and
each closed tile contains just its four vertices from $S$. The interior
of any tile is disjoint from every other closed tile. Two distinct tiles
have empty intersection, share a vertex or share a full unit segment
in a fifth-root direction. Both segment endpoints belong to $S$, so
they are corners of both tiles. Every bounded ball meets only finitely many tiles.

## Generic displacements

[Coverage by dual cells](../../TDCSG/Walls/PentagridCoverage.lean) supplies
a crossing at every physical point. The [crossing theorem](walls-rhomb.md)
gives a rhomb at each crossing and separates different interiors. Conversely,
[the corner test](walls-corners.md) recovers only such rhombs. The
[common-face theorem](../../TDCSG/Walls/PentagridFaces.lean) classifies
their intersections.

A selected label $a$ has weight between one and four. Its internal
projection plus the displacement $u$ comes from the unit cube, hence
$\|I(a)\|\le5+\|u\|$. Only finitely many such labels can project into
a bounded ball. Each base vertex supports finitely many direction pairs,
which gives local finiteness once we bound the required search region.

## The four-unit margin

A rhomb with base vertex $z$ lies in the closed ball of radius two
about $z$. This holds at the vertices by the triangle inequality and
on their convex hull by convexity. If it meets the radius-$R$ ball
about zero, every corner therefore lies in the radius-$(R+4)$ ball.
Agreement of point sets on this larger ball determines exactly the
same family of tiles meeting the original ball.

Each one-sided patch agrees on the larger ball with a generic patch.
Indeed, choose a sufficiently late stage of the same parity. Its
recovered points agree both with the one-sided limit and with a
generic four-window set. Coverage and finiteness transfer on each
ball. For disjointness and common faces, take a ball meeting both
tiles and use a single generic patch for the pair.

Finally, the observed point sets themselves eventually agree with
the corresponding one-sided limit on the enlarged ball. The theorem
`eventually_observerPenrose_tiles` therefore recovers every tile
meeting the original ball at once, even when some corners fall outside it.
