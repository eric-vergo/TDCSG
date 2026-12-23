# Independent review of exact affine capacity

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Pass.** The [synthesis](capacity-synthesis.md) matches the public
statements. I checked the definitions and proofs, rebuilt `TDCSG` and
froze [seven independent tests](../../scripts/reviews/CapacitySynthesisReview.lean)
through `import TDCSG` before reading the author checks or reports.
The tests lie in `TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.Review`.

## Register and geometry

[Encodes.width](../../TDCSG/Tensor/CapacitySynthesisBasic.lean) uses
one orthonormal encoder on the binary words. Visits to the same word
share a basis state. For each disclosed singleton the [decoder](../../TDCSG/Tiling/DistanceRecovery.lean)
acts on the survivors and recovers all logical matrix units with zero
failure. The covering walk allows tied slopes, unused rows and arbitrary
complex amplitudes. The [switch bound](referee-report-rank-code.md)
covers dimensions at least three. The [spin bound](referee-report-spin-flip.md)
supplies the qubit case even on the full cube.

The extra injectivity in `Fits` charges four distinct planar points per
bit. On an infinite orbit, [a sweep](referee-report-orbit-sweep.md) of
the overlap and one nonreal rotated copy supplies the links before
pairing or choosing the mask. The code then uses the twice-in-order
pairing. The resulting minimum is $2k$ bits and $8k$ points for $k\ge 2$.
The reachability argument also works at unequal radii. It gives no
uniform word length, margin or coherent preparation circuit.

At the [finite switch](referee-report-movable-cut.md), `register`
realizes dimension eight on 16 bits with one encoder. It corrects each
singleton but fails on the pair $\{0,2\}$, which meets two blocks.
Dimension nine fails at every width. The empty register on the empty
site set carries dimension one, so the lower cutoff matters.

## Two signs and two radii

Put $F=\sqrt{3+\varphi}$ and $H=2\sqrt{2+\varphi}$ for the golden ratio
$\varphi$. For the order-five center $c=\pm 1$ the lifts $c(2z-1)$ and
$c(-2z-1)$ retain the right and left turns respectively. A half turn
at $-c$ interchanges them. On the equal-order overlap its required
radius is at most $H$ since $4F^2=H^2+4$. In the reverse direction the
union of both lifted copies of any finite orbit is invariant for every
half-turn radius. The [mixed proof](../../TDCSG/Tensor/CapacitySynthesisMixed.lean)
uses the resulting uniform orbit bound to prove group finiteness.
[Hearn et al., Theorem 1](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf#page=4)
gives a comparison for existence at large radius.

- `endpoint` checks both common thresholds $2F$ and both unequal
  placements with half-turn radius $H<2F$. The lifts of zero at
  $-1$ and $1$ realize every minimum width.
- `finite_lifts` gives an open ball in the original overlap whose two
  signed placements have finite orbits at these very radii.
- `small_half` fixes the fivefold radius at $2F$ and takes the half-turn
  radius to zero. Every orbit is finite. `big_half` excludes unlimited
  capacity below $2F$ on the fivefold side however large the other disk.
  The least sufficient half-turn radius at fixed $2F$ remains open here.

## Which seed is fixed?

At common radius, `varying_iff_group` and `common_iff` allow one
simultaneous witness in the closed overlap inside the open union.
For admissible pairs `seed_iff` concerns a prescribed seed, while
`union_iff` and `overlap_iff` require every seed of a nonempty domain.
A half turn obstructs the universal union assertion at every positive
common radius.

[first_measure](../../TDCSG/Tensor/CapacitySynthesis.lean) states its
bound on the set satisfying `Below` and unlimited strict capacity.
Its proof passes through a subset of the [good set](../../TDCSG/CriticalRadius/OrbitDimension.lean)
of regular interior seeds with coincident strict and closed orbits.
For $(2,5)$, `strict_seeds` keeps that condition explicitly. After any
countable circle exclusions the remaining qualifying seeds have
Hausdorff one-measure at least $1/20$. Each such seed works for every
$k\ge 2$ and every lower cutoff $u<2F$ at some positive common radius
between $u$ and $2F$, already at width $2k$. By `fixed_radius`, fixing
one smaller radius bounds dimensions uniformly even over all seeds.

## Other records

I compared the public declarations added since `913ec18` with the
specialist reviews and the synthesis.

- [The rank criterion](referee-report-rank-code.md) tests separation of
  individual terms on a nonempty list anchored at the first read.
  The width-five example shares its menu
  with a qubit code. The [three-bit Bell optimum](referee-report-spin-flip.md)
  concerns approximate recovery. Testing rank savings for a width-six
  exact qutrit still requires a common menu.
- [Mechanical phases and smooth rims](referee-report-arc-rim.md)
  have separate order requirements. Positive weights apply to a
  maximal distinct walk. The rim counts use known nonempty sample
  times and retain the side at both resolutions.
- [Sevenfold rank](referee-report-cubic-torus.md) survives sparse
  subsequences of marked endpoints. This gives no finite precision
  guarantee. [Sample distance and filter stability](referee-report-filter-sample.md)
  respectively count exact coordinate replacements and bound amplitudes
  at fixed strict-triangle magnitudes.

The library build passed with existing unused-tactic warnings in
`CriticalRadius.Eight` and `CriticalRadius.Twelve`. Both the independent
and [author](../../scripts/tensor/CapacitySynthesis.lean) scripts passed strict
elaboration. Their 15 and 14 axiom checks used only `propext`,
`Classical.choice` and `Quot.sound`.

## Integrated replay

The coordinator checked 298 public [library proofs](capacity-synthesis-roots.txt)
from 67 files and 171 named [downstream proofs](capacity-synthesis-scripts.txt)
from 25 scripts. All 469 names resolved and their proof bodies passed
Lean’s default kernel on export. Only `propext`, `Classical.choice` and `Quot.sound`
appeared as axioms. All 4,654 project tests and 16 animation checks
passed. The [paired plate](movable-plate.md) reproduced byte for byte.

Use the project's local dependencies and run from the repository root.

```bash
bash <<'BASH'
set -eu
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
d=$(mktemp -d "$PWD/.lake/c27-review.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
lib=notes/proofs/capacity-synthesis-roots.txt
scr=notes/proofs/capacity-synthesis-scripts.txt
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
awk '$1 !~ /^(CapacitySynthesis|CapacitySynthesisReview|MovablePlate)$/' "$scr" > "$d/Shared.txt"
awk '$1 ~ /^(CapacitySynthesis|CapacitySynthesisReview)$/' "$scr" > "$d/Synthesis.txt"
awk '$1 == "MovablePlate"' "$scr" > "$d/Plate.txt"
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
caffeinate -i lake env lean --run scripts/plates/MovablePlate.lean --check
caffeinate -i lake test
BASH
```
