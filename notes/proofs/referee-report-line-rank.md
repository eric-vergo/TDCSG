# Independent review of the line and rank bounds

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The two bounds hold in the stated affine support model. The same
two-row placement attains the minimum width, the minimum off-line
count and the exact read threshold. At logical dimension $k\ge2$ it
uses $2k$ bits and $8k$ distinct planar sites, of which $4k-2$ are off
the axis. It resolves the entire hidden-word register with $q$
labelled rank queries exactly when $q\ge 2k$.
[Independent Lean checks](../../scripts/reviews/LineRankReview.lean)

## What the bounds use

- The off-line argument sorts the link directions transverse to the
  prescribed line and charges each such direction occurrence to a
  distinct address off the line. A valid cut appears in the resulting
  prefix, including when some switches have the same threshold.
  Removing fixed bits preserves the code on the retained register.
  The rank constraints and ordered trailing block exclude repeated
  words and nonlocal one-bit pairs in a putative counterexample.
  The amplitude budget rules out a short prefix for $k\ge3$.
  At $k=2$, the trailing block forces the eight-row interval order and
  parity rigidity rules out the short prefix.
  [Geometry](../../TDCSG/Tensor/OffLineGeometry.lean)
  [Locality](../../TDCSG/Tensor/OffLineLocality.lean)
  [Budget](../../TDCSG/Tensor/OffLineBound.lean)
- The rank lower bound uses one covering walk for the query words and
  the code support. At minimum width and $k\ge3$, recovery forces
  alternating occupied rows and complements opposite each other on
  the occupied parity. A separating list must query at least one
  intermediate row in each opposite pair. This propagates the rounding
  error of a rational kernel vector around the even rows, forcing a
  signed collision if there are fewer than $2k$ queries. The separate
  four-cube collision covers $k=2$ even for arbitrary query words.
  [Spacing](../../TDCSG/Tensor/RankQutritSpacing.lean)
  [Occupied turns](../../TDCSG/Tensor/RankQutritTurns.lean)
  [Support](../../TDCSG/Tensor/RankQutritSupport.lean)
  [Reads](../../TDCSG/Tensor/RankQutritReads.lean)
- The recovery condition is scalar compression of the erased-bit
  matrix units. Knill and Laflamme's Theorem 3.2 gives the corresponding
  equal-diagonal and zero-off-diagonal conditions on error products.
  Grassl, Beth and Pellizzari specify the known-location erasure
  model. The comparison to Lu and Ye is about doubly resolving sets
  and coin weighing. Here the query answers preserve the absolute
  Hamming distances, including the anchor distance.
  [Knill and Laflamme](https://arxiv.org/pdf/quant-ph/9604034#page=13)
  [Grassl, Beth and Pellizzari](https://arxiv.org/abs/quant-ph/9610042)
  [Lu and Ye](https://arxiv.org/abs/2012.00396)

## Independent checks

| Lean declaration | Result checked |
| --- | --- |
| `strip_menu` | At every positive width the strip realizes exactly the first $2m-1$ ordinary interval rows. An extra row would exceed the geometric menu bound. |
| `strip_read_iff`, `strip_joint` | The shortened first-switch queries fit within that prefix. At $m=2k$ the upper bound matches the universal lower bound for every $q$, including zero. Higher budgets can repeat queries. |
| `complete_menu_cost`, `strip_no_complete_menu` | On any placement, $2m$ distinct realizable rows require at least $2m-1$ addresses off a proper line. The strip uses $2m-2$ off the axis and cannot support a stable menu with $2m$ distinct rows. |
| `dimension_one` | A real one-bit register on the axis satisfies every singleton recovery test in dimension one with zero off-line addresses. |
| `orbit_joint_bounds` | On any infinite orbit, one injective placement at width $2k$ carries the encoder and the exact read threshold. The same placement obeys the off-line lower bound for every line, including a singleton. The strip witnesses equality for the off-line bound. |

I also checked the six-bit matched control on a single orbit. Its
five-read menu and its qutrit menu use the same bank with two different
groupings. The older five-bit control has every bit active and allows
both a protected qubit and exactly four reads. The hypothesis $m=2k$
in the rank bound is essential.
[Six-bit control](../../scripts/tensor/RankQutrit.lean)
[Five-bit control](../../scripts/reviews/RankCodeReview.lean)

The proof notes and the related entries in the physics directions,
research agents and tensor and tiling role briefs agree with the
checked scope. State the complete-walk sufficiency in the
rank note with its placement explicit. Realizing every row of one
walk on the placement suffices for the read upper bound. The
minimum-width encoder supplies the matching lower bound. The cheap six-bit control has a
complete walk and shows why the encoder hypothesis matters.
[Rank note](rank-qutrit.md)

The erasure is of a disclosed register bit. The rank reads are chosen
in advance and identify a term among all $2^m$ possibilities. The
checks cover exact rank and exact recovery. Adaptive read cost,
finite read precision, the erasure of geometric vertices and a uniform
boundary margin for the unit-spaced strip remain open here. The
five-bit control suggests testing whether one placement can protect
a qutrit on seven bits and resolve all $2^7$ hidden terms with six
queries.

## Reproduction

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
for script in LineRankReview OffLine RankQutrit RankCodeReview; do
  env LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true -DautoImplicit=false \
    -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true \
    scripts/*/"$script.lean" || exit
done
```

The public build passed with existing unused-tactic warnings in
`CriticalRadius/Eight.lean` and `CriticalRadius/Twelve.lean`. The strict
script checks reported only `propext`, `Classical.choice` and `Quot.sound`
for the printed declarations.
