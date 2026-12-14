# Why exact displacement recovery forces zero area

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $F$ be a Borel embedding of the plane into the union of two closed disks.
Choose a measurable address $a(x)$ from a countable set of points.
Suppose that whenever a disk word takes $F(x)$ to $F(y)$ we have
$x-a(x)=y-a(y)$. **If each encoded point has infinite orbit, the image
has area zero.** This holds for unequal orders and radii. For order five
and common radius $r\ge 2\sqrt{4-\sqrt5}$ the orbit hypothesis holds
everywhere in the union, including at equality.

## Counting distinct images

Consider a countable group $G$ acting by measure-preserving maps and
a measurable set $T$ meeting each orbit at most once. The saturation
of $T$ consists of all points reachable from it. Its mass is

$$
\mu\left(\bigcup_{g\in G}gT\right)=\int_T |Gx|\,d\mu(x),
$$

with infinite orbits counted as $+\infty$. To see this, enumerate
the group as $g_0,g_1,\ldots$, allowing repeats. Assign each reachable
point to its first translate, giving disjoint measurable sets
$C_i=g_iT\setminus\bigcup_{j<i}g_jT$. Pull each back to
$B_i=g_i^{-1}C_i\subseteq T$. These sets have $\mu(B_i)=\mu(C_i)$.

For $x\in T$, the indices with $x\in B_i$ give distinct points
$g_i x$ by disjointness. They exhaust $Gx$. Indeed, if an orbit point
belongs to $C_i$, its preimage under $g_i$ lies in $T$ on the orbit
of $x$, so it must equal $x$. Integrating the sum of the indicators of
$B_i$ now gives the formula, even if the stabilizers vary with $x$.

If the saturation lies in $D$ and every orbit represented in $T$ has
at least $N$ points, then $N\mu(T)\le\mu(D)$. For infinite orbits
and finite $\mu(D)$ this forces $\mu(T)=0$. The count is over
distinct images. An infinite group can act trivially and give only
one image per point.

## Applying the formula one address at a time

For fixed $p$, the set $T_p=F(\{x:a(x)=p\})$ is Borel by the
embedding hypothesis. Two points of $T_p$ in one orbit come from
inputs with $x-p=y-p$, hence $x=y$. Disk words generate a countable
group of [area-preserving permutations](../../TDCSG/Walls/MeasureTransport.lean)
and keep the disk union invariant. The union has finite area, so
each $T_p$ is null. The image is a countable union of these sets.

This applies to the [nearest Penrose vertex](../../TDCSG/Walls/PlaneFoldAddress.lean)
with its measurable tie rule. It requires neither an edge budget nor a
word joining every pair with equal displacements. The [explicit plane fold](walls-plane-fold.md)
has null image throughout its range $r>\sqrt{3+\varphi}$ by a separate
argument using disjoint translates, with $\varphi=(1+\sqrt{5})/2$. The general proof here uses infinitude on
the encoded image and makes no claim for encodings using finite orbits.

[Lean proof](../../TDCSG/Walls/TransversalAreaOrbit.lean) ·
[Fivefold threshold](../../TDCSG/Supercritical/FiveExact.lean)

Import `TDCSG.Walls.TransversalAreaOrbit`. The mass formula is
`TDCSG.measure_iUnion_smul_eq_lintegral_encard_orbit` and its packing
bound is `TDCSG.mul_measure_le_of_orbit_transversal`.
The disk applications are `TDCSG.volume_range_eq_zero_of_orbit_displacement`
and `TDCSG.Five.Label.volume_range_eq_zero_of_orbit_planeResidual`.
