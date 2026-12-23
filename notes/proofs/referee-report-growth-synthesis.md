# Independent review of capacity growth

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Verdict.** The [classification](growth-synthesis.md) and the
[abstract and §§3.8–3.9](../physics.md) agree with the public library.
The integer degrees are sharp. The optimal quadratic coefficient remains
open. The two refinements in the article and the clearance results below
are written mathematics.

## What Lean checks

I inspected the definitions and proofs, built the library and froze
[eight downstream tests](../../scripts/reviews/GrowthSynthesisReview.lean) through
`import TDCSG` before comparing the author material. The [register](../../TDCSG/Tensor/CapacitySynthesisBasic.lean)
requires distinct endpoints, one orthonormal encoder supported on realizable
words and exact recovery after every disclosed one-qubit loss. At dimension
$k\ge2$, the minimum width $2k$ requires $8k$ sites. In the growth
classification both orders are at least two.

* [Growth.grid and square](../../TDCSG/Tensor/GrowthSynthesisSeed.lean)
  replay both signs from the actual seed and translate the cut thresholds.
  For least common multiple at least three a coefficient square of side
  $4t$ gives dimension $t^2$ at radius $|z|+64t+20$ for integers $t\ge2$.
  Choosing the largest admissible integer $t$ gives a quadratic lower
  bound at every sufficiently large radius for that seed. The
  [lattice count](referee-report-growth-bounds.md) is uniform in the seed.
* `Growth.half` and `real` separate the two heights from the collinear case.
  For two half turns only real seed sets admit degree zero, vacuously.
  For every nonreal seed the threshold for dimension $k$ lies between the
  strict lower bound $8k-2$ and the sufficient $|z|+8k+20$.
* [Growth.eventually_infinite](../../TDCSG/Tensor/GrowthSynthesis.lean)
  unfolds either mixed order using an overlap seed before enlarging the
  disks. At noncrystallographic least common multiple the threshold
  precedes the dimension. It can depend on the seed. `no_common_radius`
  exhibits an exterior singleton at each proposed radius and every
  dimension at a larger radius for that same seed.
* `bound_iff`, `tight_iff`, `fixed_iff` and `uniform_iff` require both orders
  at least two. `common_constant` derives a single unrestricted bound
  from separate minimum-width bounds at every seed. The proof of
  `bound_iff` supplies $C=25/3$. This includes unbounded sets and the
  empty set. The result compares polynomial bounds across radii. It
  makes no pointwise width-reduction claim for a general finite orbit.

## Checks of the written arguments

1. **Two half turns.** At $z=x+iy$, $y\ne0$, the active edges of
   $(-1)^t(z-2t)$ are consecutive. Edge $t$ has squared cost
   $y^2+(x-2t-1)^2$. Index zero needs an incident edge, and $8k-1$
   edges require horizontal reach $8k-2$ plus the distance to the nearest
   odd integer. Both conditions suffice together because the interval
   is connected. Pairing successive reachable vertices fixes the same
   midpoint and gives distinct upper endpoints. Rotation then supplies
   the ordered slopes. This confirms attainment including ties.
2. **Tap span.** For $q=2w+1$, slope $w/q$ and zero mask, tap $2j$ starts at
   $j-w$ modulo $q$. Cell $w+i$ reads true precisely for $j<i\le j+w$.
   The extra cell is zero by the column counts. Two nonadjacent zeros
   would require $2w+1$ changes with only $2w$ available. The remaining
   $2w-1$ cells allow exactly $w$ starts, all used. Multiplication by
   $2=(-w)^{-1}$ gives largest tap gap three and minimum span $2w-2$.
   This uses independent phases. The [rank cost](referee-report-line-rank.md)
   uses a complete menu on the same placement and predetermined reads.
   The [strip profiles](referee-report-strip-labels.md) can lose information
   while preserving all optimal encoders for $k\ge2$.
3. **Other comparisons.** The [unequal radii and recovery review](referee-report-reference-window.md)
   confirms the frozen half-turn bound. For the cyclic survivor order,
   averaging cancels the cross terms. The positive eigenvalues $1/3$
   and $1/\sqrt3$ give Bell probability $(4+\sqrt3)/12$ by basis
   discrimination. The rephased columns share the factor $\omega^{-t}$
   at loss $t$. These calculations require cyclic ordering. The
   [rim deletion and tap review](referee-report-arc-deletion.md) allows
   separate deletion indices. The [censored crop](referee-report-censored-sweep.md)
   starts above onset and censors endpoints. On its line section, the
   [translation estimate](referee-report-triangle-uniform.md) depends on
   integer independence. The [sample inverse](referee-report-phase-distance.md)
   uses field coefficients. The displayed mixed mask has only three
   residues modulo nine, so the complex cubic and dense-field approximation
   give the claimed instability.

## Sharp clearance in a ball, written proof

For $k\ge2$ require one witnessing cut per occupied word, with every labelled endpoint
at Euclidean distance at least $\epsilon>0$ from that line. Suppose the
sites lie in a closed ball of radius $R>0$. Then
$$
\epsilon < R\sin\frac{\pi}{4k}.
$$
Every such margin is attainable at width $2k$ if the available sites are
dense in the ball.

Some bit varies across the support since $k\ge2$. By
[exact recovery](../../TDCSG/Tiling/DistanceRecovery.lean) the two bit
projectors compress to scalars, both positive since both values occur.
The restricted columns on each slice are orthogonal and nonzero. Thus
the number $p$ of occupied words is at least $2k$.

Order their unit normals modulo sign around a half-circle, ending at
the negative of the first. Complementing all selections preserves the
word. For each gap $\alpha$, some link reverses its selected endpoint,
since the flanking words differ. Its displacement $v$ has opposite
projections on the two oriented normals $u,u'$, each of absolute value
at least $2\epsilon$. Thus
$$
4\epsilon\le |(u-u')\cdot v|\le 4R\sin(\alpha/2).
$$
The smallest gap is at most $\pi/p$. Equality at the proposed bound
forces $p=2k$ and equal gaps. Every reversed link must then span the
unique diameter parallel to $u-u'$. Injectivity permits at most one
such link per gap. At width $w$ all $2w\ge4k$ links reverse at least
once between the first cut and its complement, impossible in $2k$ gaps.

Conversely use $2k$ equally spaced diameter directions, each carrying
two consecutive links of the twice-through walk. Orient labels to start
at the zero word. The intervening bisecting lines stay at least
$R\sin(\pi/(4k))$ from each ideal endpoint and visit the even rows,
which support the [complementary-pair code](../../TDCSG/Tiling/PatternCapacityLower.lean).
Strict slack permits choosing all endpoints distinctly from the dense
set while preserving the signs and required clearance.

For an infinite fivefold orbit above onset $R_5$, the
[closure argument](../../TDCSG/Tensor/CensoredSweepOrbit.lean) supplies
the central ball of radius $r-R_5$ and the orbit lies inside radius
$r+1$. Applying the two bounds and using $\arcsin x=x+O(x^3)$ at zero
gives largest dimension $\pi r/(4\epsilon)+O_\epsilon(1)$ as $r$ grows
with $\epsilon$ fixed.

## Dilated grid, written proof

For fixed orders at least two with least common multiple in $\{3,4,6\}$,
use the [translation grid](growth-grid.md) at zero. Let $\Delta>0$
be the absolute determinant of the two steps. Dilate the coefficients
by an integer $L\ge1$. The endpoints have norm at most $16LN$ and
distinct primitive directions have determinant magnitude at least
$L^2\Delta$. For neighboring directions $v,w$ with angular gap
$\alpha$ modulo $\pi$, the bisector misses $v$ by
$$
|v|\sin(\alpha/2)\ge |\det(v,w)|/(2|w|)\ge L\Delta/(32N).
$$
For each endpoint a nearest bisector is adjacent. These cuts realize
the ordered switches. Repeating the original steps costs radius
$16LN+20$. With $N=4t$ and $L=\lceil32N\epsilon/\Delta\rceil$ this is
at most $20+64t+8192\epsilon t^2/\Delta$. Hence for $r\ge40$ take
$$
t=\left\lfloor\min\left(r/256,\sqrt{\Delta r/(32768\epsilon)}\right)\right\rfloor .
$$
Whenever $t\ge2$, dimension $t^2$ fits. Together with lattice counting
and normal packing at $R=r+1$ this gives order
$\min(r^2,r/\epsilon)$ on that range, with order-dependent constants.
The same lower bound at a fixed seed replaces $r$ by $r-|z|$ in the
construction. A next test is to formalize equality exclusion and compare
clearance with a bound on the number of generator letters per endpoint.

## Verification

The library build passed with existing unused-tactic warnings in
`CriticalRadius/Eight.lean` and `Twelve.lean`. The following strict checks
passed. The [author](../../scripts/tensor/GrowthSynthesis.lean) and independent
scripts print axioms for ten public growth theorems and fourteen downstream
tests between them. These and the eight strip probes report only
`propext`, `Classical.choice` and `Quot.sound`.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
for f in TDCSG/Tensor/GrowthSynthesis{Seed,}.lean scripts/*/GrowthSynthesis{Review,}.lean scripts/reviews/StripLabelsReview.lean
do
  env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
    -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true "$f" || exit 1
done
```

I checked the [original disk convention](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf#page=2),
[recovery criterion](https://arxiv.org/pdf/quant-ph/9604034#page=13)
and [known erasure model](https://arxiv.org/abs/quant-ph/9610042).
The [original checksum article](https://doi.org/10.1109/TIT.1984.1056962)
was inaccessible through the publisher. I compared the
[later definition](https://arxiv.org/pdf/2001.05787#page=2) with the
[internal proof](../../TDCSG/Smoothing/RimDeletionChecksum.lean), which
uses right-counted weights and proves uniqueness at the stated length.

## Integrated replay

The coordinator checked 354 public [library proofs](growth-synthesis-roots.txt)
from 76 files and 178 named [downstream proofs](growth-synthesis-scripts.txt)
from 28 scripts. All 532 names resolved and their proof bodies passed
Lean’s default kernel on export. Only `propext`, `Classical.choice` and `Quot.sound`
appeared as axioms. All 4,654 project tests and 16 animation checks
passed. The [paired plate](strip-plate.md) reproduced byte for byte.

Use the project's local dependencies and run from the repository root.

```bash
bash <<'BASH'
set -eu
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
d=$(mktemp -d "$PWD/.lake/c28-review.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
lib=notes/proofs/growth-synthesis-roots.txt
scr=notes/proofs/growth-synthesis-scripts.txt
awk 'BEGIN {print "import TDCSG"} {print "#check " $2; print "#print axioms " $2}' \
  "$lib" > "$d/Public.lean"
caffeinate -i lake env lean "$d/Public.lean"
caffeinate -i lake env leanexport TDCSG -- $(awk '{print $2}' "$lib") > "$d/Library.ndjson"
caffeinate -i lake env leanchecker --from-export "$d/Library.ndjson"

for m in $(awk '{print $1}' "$scr" | sort -u)
do
  caffeinate -i lake env lean -R scripts -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true -o "$d/$m.olean" scripts/*/"$m.lean"
done
awk '$1 !~ /^(Growth[A-Za-z]+|StripLabels[A-Za-z]*|StripPlate)$/' "$scr" > "$d/Shared.txt"
awk '$1 ~ /^(Growth[A-Za-z]+|StripLabels[A-Za-z]*)$/' "$scr" > "$d/Synthesis.txt"
awk '$1 == "StripPlate"' "$scr" > "$d/Plate.txt"
for group in Shared Synthesis Plate
do
  names="$d/$group.txt"
  imports=$(awk '{print $1}' "$names" | sort -u)
  awk '{print "import " $1}' "$names" | sort -u > "$d/Controls.lean"
  awk '{print "#print axioms " $2}' "$names" >> "$d/Controls.lean"
  caffeinate -i lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean "$1/Controls.lean"' sh "$d"
  caffeinate -i lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec leanexport "$@"' \
    sh "$d" $imports -- $(awk '{print $2}' "$names") > "$d/$group.ndjson"
  caffeinate -i lake env leanchecker --from-export "$d/$group.ndjson"
done
caffeinate -i lake env lean --run scripts/plates/StripPlate.lean --check
caffeinate -i lake test
BASH
```
