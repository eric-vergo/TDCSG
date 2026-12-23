# Thirty-two distinct rows on the finite fivefold orbit

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

![Two consecutive affine cuts in a 71-site orbit and the ray obstruction at width seventeen](../figures/tiling/movable-plate.svg)

At radius $\sqrt{6-\sqrt5}$, two closed disks centered at $-1$ and $1$
each turn through one fifth of a revolution. The orbit from zero has
71 sites. Each copy uses four distinct sites in two links. A cut must
split every link, and each bit compares which endpoint of each of its
two links lies above the cut. For $2m$ distinct rows, the sharp width
is $m=16$ with affine cuts and $m=13$ with strict cuts through zero.
[Finite orbit and centered bound](../../TDCSG/Tensor/FiniteSwitch.lean)
· [Movable cut theorem](../../TDCSG/Tensor/MovableCut.lean)

## The two drawn cuts

The 32 links use 64 sites. Number links and bits from zero, and give
bit $j$ links $j$ and $j+16$. With $\zeta=e^{2\pi i/5}$, cut 16 takes
$2\operatorname{Re}z+47\operatorname{Im}z/\operatorname{Im}\zeta>-8$
as its upper side. Cut 17 changes the coefficient of $\operatorname{Re}z$
to $-2$. The change reverses link 16, giving
`1111111111111111` and then `0111111111111111`. The drawn segments
join the linked sites. The 32 witnesses and the exact set of rows
persist under sufficiently small independent displacements of the
labelled sites. [Link and line data](../../TDCSG/Tensor/MovableCutPlate.lean)
· [Downstream checks](../../scripts/plates/MovablePlate.lean)

## The two opposite rays

At width 17, a witness separates 34 selected sites per side. Slide
its threshold slightly to keep all selected signs strict, then take
the side away from zero. Those 34 sites and their opposite sites
leave at most three orbit points in the closed strip between the cut
and its reflection. The diagram rotates the orbit line through
representative 29 to the horizontal. Along its positive ray the
points are $u,2\phi u,\phi^3u,2\phi^2u$, where $\phi=(1+\sqrt5)/2$.
The hypothetical strip shown would contain zero and both innermost
opposite pairs. That would require five sites in the strip. So
the three outer sites on each ray agree in side membership at every
witness. [Ray certificate](../../TDCSG/Tensor/MovableCutBoundRay.lean)

Two selected sites with identical side histories would belong to
different links. One link would then be redundant for recovering the
rows. Sorting the remaining link differences by slope gives at most
33 sign patterns up to simultaneous reversal, which cannot support
34 distinct rows. Hence at most one site from each outer triple can
be selected. That leaves at most $65+2=67$ sites for the 68 labels.
Width 18 and above exceed the orbit size alone. With repeated readings,
a separate width-17 walk on this orbit attains 18 distinct rows.
[Affine upper bound](movable-cut-bound.md)
· [Walk with repetitions](../../TDCSG/Tensor/MovableCutRetrace.lean)

## Reproduce

The SVG uses floating-point screen coordinates. Lean checks the orbit
and link counts, the side colors and the displayed words, the ray
positions in the exact geometry, and the two width bounds. The second
command compares the SVG byte for byte.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean --run scripts/plates/MovablePlate.lean --plate
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean --run scripts/plates/MovablePlate.lean --check
```
