# Recovering a fivefold orbit after erasure

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**One translated internal chart determines the radius and physical orbit
even after erasing a half-plane.** The observer knows the surviving
occupation bits and the erased region. The internal axes and scale are
fixed. The chart index, translation and original seed can be unknown.

Take infinite closed fivefold orbits with radii $r\ge s>R$, where
$R=\sqrt{3+\varphi}$. Let $A,B$ be arbitrary internal translates of
one [chart](walls-star-model.md) from each orbit. Either $A=B$ and
both radii and orbits agree, or $A\setminus B$ has bounded gaps.
This is `eq_or_relativelyDense_sdiff` in [OrbitRow](../../TDCSG/Walls/OrbitRow.lean).
Thus if the surviving region contains arbitrarily large disks, its
occupation bits determine the entire translated chart
(`recover`). Conversely, changing the seed within an orbit cyclically
reindexes the five charts and translates each individually
(`samples_of_mem_orbit`, `orbit_eq_iff`).

## Where the extra sites come from

Write $T$ for the seed threshold, $K_r=\{T\le r\}$ and
$H_r=\overline{\{T<r\}}$. For a physical offset $x$, set
$$
A(r,x)=\{I(a):\operatorname{weight}(a)=0,\ 2P(a)-x\in K_r\}.
$$
Every such [row](../../TDCSG/Walls/OrbitRowBasic.lean) is a translated
chart. Choose $b$ of weight zero with $T(2P(b)-x)<r$ and translate
chart zero of that seed by $I(b)$ (`exists_sample`). Each original
chart is itself a row (`sample_eq_row`). A shared site of two translated
charts gives a common origin. Recentering there makes each offset the
negative of the corresponding physical endpoint. Equal offsets then
give a shared physical point, so at equal radii the orbits coincide.
Disjoint charts already have bounded gaps on each side.

For aligned rows suppose no $z$ has $T(z-x)<r$ and $T(z-y)>s$.
Translation by $x-y$ sends $\{T<r\}$ into $K_s$. Its image is open,
so each image point is an accumulation point of $K_s$. By
[the accumulation theorem](../../TDCSG/Walls/CutDescentLimits.lean) these points lie
in $H_s$, including when $K_s$ has isolated points. Taking closures gives
$$
H_r+(x-y)\subseteq H_s\subseteq H_r.
$$
Iterating a nonzero shift contradicts boundedness of the nonempty $H_r$.
[Strict diameter growth](walls-orbit-meter.md) then forces $r=s$.
For distinct parameters the strict witnesses form a nonempty open physical region.
Paired rounding gives bounded gaps among the corresponding internal
sites (`relativelyDense_strict`).

## What finite observations can decide

For distinct radius-offset pairs above $R$, `exists_strict_test` gives
a separating weight-zero label with $\|I(a)\|\ge H$ for any $H$,
allowing either order of the bits. The strict inequalities persist
on an open neighbourhood of the pair. A finite subcover supplies
[one finite menu](../../TDCSG/Walls/OrbitRowMenu.lean) for any compact
set of distinct pairs, even outside an erasure with arbitrarily large
holes. For finitely many pairwise disjoint compact parameter classes,
`exists_strict_menu` identifies the class. Fixed-site occupancy is
closed in both parameters, and exact observations on any fixed set
have measurable fibres since all possible sites lie in a countable
module (`measurableSet_row_inter`).

The [Lean controls](../../scripts/walls/OrbitRow.lean) show the limits.
At a common eligible seed and chart index the smaller chart is strictly
contained in the larger one. Erasing just the excess leaves identical
records with bounded gaps. Every bounded crop of the radius-four tip
chart occurs unchanged at a larger radius. At $R$ no strict occupied
test is possible. Orbit recovery after erasure at $R$ and bounds on menu size
remain open here.

For comparison, [Keller and Richard, Theorem A1](https://arxiv.org/pdf/1702.02383#page=7)
study a fixed compact window with aperiodic interior.
[Li and Boyle, §II.C and Eq. (5)](https://arxiv.org/pdf/2311.13040#page=3)
distinguish recovery of a tiling from its complement and recovery of
coherent quantum states. The results here concern classical occupation
records. They give no quantum error correction criterion by themselves.
