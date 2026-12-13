# Separation from tiles outside a vertex star

In a locally finite edge-to-edge tiling by detected pentagrid rhombs, the open
disk of radius one half centered at a vertex meets only tiles containing that
vertex. Equivalently, if `p ∈ S`, `T ∈ rhombTiles S`, `p ∉ T`, and `q ∈ T`,
then `1 / 2 ≤ ‖q - p‖`.

At a vertex of an incident rhomb, write the corners as `p`, `p + v`,
`p + w`, and `p + v + w`. The unit vectors `v` and `w` are signed
pentagrid directions. The absolute real part of `v * conj w` is either
`(φ - 1) / 2` or `φ / 2`. Both values are at most `5 / 6`, so the
absolute imaginary part exceeds `1 / 2`. Multiplication by `conj w`
sends the edge from `p + v` to `p + v + w`, measured from `p`, to a
horizontal segment at this imaginary height. Swapping the directions
gives the same distance bound on the other edge opposite `p`. The two
neighbors `p + v` and `p + w` cannot be endpoints of a unit edge,
since unit length would require the real part to equal `1 / 2`.

An incident tile and a tile missing `p` can therefore share only an
empty face, a corner away from `p`, or one of the two opposite edges.
The open disk is disjoint from each such shared face. Local finiteness
gives finite closed unions of the tiles meeting the disk, grouped by
whether they contain `p`. They cover the disk, and their intersections
with it are disjoint. The disk is connected and contains `p`, so only
the union of incident tiles can meet it.

Lean theorem — `TDCSG.Five.Label.RhombTiling.separated_from_tile`.
