# Integrated review of finite switch synthesis

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The finite-orbit and switch synthesis claims hold with their stated
hypotheses. At the first nonzero switch from zero, 71 sites suffice for
17 groups of four. Every prescribed switch walk has a stable realization
through width 13. Width 14 already has enough sites and a walk with too
many distinct rows for a centered realization. The four-copy figure
exhibits two different exact menus on the same sixteen positions. One
menu allows exact correction of a known singleton erasure for a qubit,
and the other excludes such a qubit.

I read the definitions, theorem types, hypotheses and proofs first.
I staged the downstream statements against the sole import `TDCSG`,
rebuilt the public target, and ran the new tests and SVG replay before
reading the authors' reports and companion scripts. I then checked the
synthesis, the physics article and the current research notes against
the results already reviewed in the nine specialist directions.
[Independent Lean tests](../../scripts/reviews/SwitchReview.lean)

## Finite geometry and scope

The proof of `orbit_eq` takes two inclusions. A finite list contains
zero, and each clockwise generator either fixes a point outside the
active disk or maps it back into the list. Fifth-power identities give
closure under the inverses. Each listed representative is reached by
a valid word, and negation exchanges the disks and reaches its
opposite. Injectivity of the cyclotomic embedding transfers the checked
distinct coefficient tuples to distinct complex sites. For the smaller
orbit bound, the same closure test treats points at distance exactly
$r_*=\sqrt{6-\sqrt5}$ as inactive only at radii strictly below $r_*$.
The equality certificate retains those turns.
[Orbit proof](../../TDCSG/Tensor/FiniteSwitchOrbit.lean)

The independent `frontier` test expands all four signed generators
from the seed using exact disk tests, without supplying the published
reachability words or a candidate trap. It stabilizes at nine sites for
squared radius 3, and at 71 sites for squared radius $7-2\phi$. Every
enumerated threshold site occurs in the published list. Of these points,
34 have positive real part. Grouping the nonzero points by vanishing
imaginary part of the cyclotomic product $\bar x y$ gives 27 lines
through zero. This calculation checks the finite data. The universal
smaller-radius bound and exact complex-orbit equality use the library
proofs.

For each positive width through 13, the construction uses $2m$
increasing right-half-plane slopes and their negatives. The order of
switches and the starting bits change the labels. A strict centered
witness can be oriented so its linear form $ax+by$ has $b\ge0$.
On the right the negative signs form a prefix of the 26 slopes.
Negation determines the left signs. Strictness decides the vertical
sites from the sign of their height and excludes the origin. Thus the
prefix length determines the partition word, with the local side flags
absorbing reversal. This gives at most 27 distinct words on any placement
in the threshold orbit. The twice-in-order width-14 walk needs 28.
The upper bound uses the fixed centered witnesses in `StableTable`.
The exact menu in that definition still ranges over all admissible
affine lines. The hypotheses on radius and width are checked separately
in `menu_iff`, `all_walks_iff` and `sites_iff`.
[Sharp bounds](../../TDCSG/Tensor/FiniteSwitch.lean)

In downstream tests, `site_boundaries` admits 17 groups, rules out 18
at the threshold, and rules out three groups at radius 1.
`width_thirteen` starts the twice-in-order walk with alternating bits.
`width_fourteen_obstruction` combines an actual 56-site supply with
the centered obstruction. `repeated_walk` tests three copies and a
nonconstant mask. Its visits at slots zero and two coincide, and the
all-zero word stays outside the entire affine menu.

## Changing labels on sixteen sites

The positive-right representatives and the swapped-disk paths to
their opposites replay in execution order. The figure's chords join
successive turn endpoints checked with closed-disk membership.
At slot five the right-hand points 5, 6 and 7 are above the separator.
Applying the two pair assignments reads `0111` and `1101`. Both tables
contain eight different rows and return to zero on the last flip.
`same_points_different_menu` proves range equality and checks
`0111` as a word in the standard menu and outside the star menu.
[Plate proof and generator](../../scripts/plates/SwitchPlate.lean)

The exact drawing replay was byte-identical. I rendered the SVG at
1476 × 902 using `rsvg-convert` and inspected the complete figure.
The two disks, marked center and seed, labelled representatives, chord
legend and separator are visible. The highlighted rows agree with the
color sides and the printed pair assignments. Screen positions and
circle outlines use floating-point display coordinates. Legal turns
and separator signs are checked in the exact model. Section 3.6 of the
physics article correctly describes the half rotation of the separator,
the two code supports and the independent mechanical control.
[Figure](../figures/tiling/switch.svg) ·
[Physics §3.6](../physics.md#36-how-much-comes-from-the-points-and-how-much-from-the-labels)

`permuted_language` and `mechanical_counterprobe` use slope $4/9$
and taps $6,2,4,0$. The phase language has eight words, so lack of
enough readings cannot explain the obstruction. Even with a common
column mask and a different choice from the closure of the phase
family for every row, these taps cannot supply the star. In the
general proof, finite projection preserves the closure restriction,
and phase reflection exchanges every two-tap reading, including
floor ties. Three nested prefix columns cannot all receive different
polarities. The earlier review checks the matching three-site control.
[Mechanical classification](../../TDCSG/Tiling/StarTable.lean)

`qubit_separation` defines support by actual affine realizability on
each labelling. With that support it constructs a standard qubit and
excludes any star qubit, quantifying over all complex amplitudes and a
decoder for each known singleton erasure. `star_capacity_boundaries`
checks the jump from six to seven sites and excludes logical dimension
three at width 13. The general upper bound isolates the two-word
fibers by differences of compressed prefix tests. For a qubit, the
free-bit test forces a four-dimensional span of flattened fibers,
and adjacent nonzero fibers are proportional. Four independent
indices need seven positions. The separated Pauli fibers provide the
matching encoder. The protected star qubit has distance two by the
earlier independent proof. The failing prefix site in a pair with the
free bit may depend on the encoder.
[Capacity proof](../../TDCSG/Tiling/StarCapacity.lean) ·
[Distance proof](referee-report-star.md)

## Transfers and their hypotheses

The exact affine menu forgets order and multiplicities. The strict
witnesses and injectivity survive independent motion of each labelled
point in one open neighborhood, while orbit membership is required
at the original placement. For $2m$ distinct rows, even containment
in an affine menu forces a permutation into a double occurrence walk.
The sensor converse requires the ordered registered packets and the
necklace lower bound on its radius. The forward installation accepts
repeated rows. `common_star` combines the four-site star on any
admissible necklace orbit with distinct weight-zero sensor sites,
chosen after the common exclusion is disclosed. The placements share the word table and use
independently chosen sites.
[Switch synthesis](../../TDCSG/Tensor/SwitchSynthesis.lean) ·
[Sensor criterion](../../TDCSG/Walls/SwitchTable.lean)

For the rank experiment I checked the order of quantifiers in
`physical_rank`. It fixes one admissible line per packet before a
term and a set of survivors are chosen. One missing column identifies
the ends of an edge whose mismatch counts differ by one, so the
unknown packet's rank is ambiguous. The result concerns the classical
rank of a term, while the code comparison concerns preservation of an
arbitrary logical state with the erasure location known.
[Rank experiment](../../scripts/tensor/SwitchSynthesis.lean)

I compared the synthesis with the individual reviews since
`79f04db`.

| Directions | Claim checked and boundary |
|---|---|
| 1, 2, 3 | Linear **pair-test depth** for fivefold arrivals at $5/2$ does not bound the internal crop of an installed switch table. The ordered sensor criterion and the sharp planar rank floor apply to their own experiments. [Loss checks](referee-report-loss.md) · [Sensor checks](referee-report-sensors.md) · [Menu checks](referee-report-menus.md) |
| 9, 10 | The marked sevenfold path above the stated radius preserves rational dimension three on every infinite subsequence. The supplied square schedule gives no finite detection cost. Mahler's mixed deletion and replacement budget is exact for whole rows and chain totals under its stride hypotheses, as checked by `MenuReview.Rows.mixed_iff`. [Path checks](referee-report-paths.md) · [Mixed-budget check](../../scripts/reviews/MenuReview.lean) |
| 7, 8 | The $1,1,\sqrt2$ stability estimate requires taps at two or more locations. The rim example gives exact separated-set counts 8 and 1458 at tolerances $1/2$ and $1/80000$ on the same layer. A missing observation is a separate question at either tolerance. [Sensor checks](referee-report-sensors.md) · [Rim counts](rim-resolution.md) |
| 4, 11 | The even interval result concerns optimal encoders and excludes every loss of size at least two at $m=2k$, $k\ge2$. The fourth-power Bell failure bounds concern the fixed golden triangular encoder and its optimal decoder. They do not bound a different encoder on a different menu. [Menu checks](referee-report-menus.md) · [Bell checks](referee-report-loss.md) |

## Limits and reproduction

The centered argument leaves the maximum width with freely translated
strict witnesses open. It also leaves open which individual repeated-row
walks fit at widths 14 through 17. The finite-orbit menu is an existence
construction and gives no general least turn count or quantitative
perturbation margin. Coherent preparation requires an additional operation on the register. I checked the integration of the
specialist results against their sources and prior reviews. Their
individual kernel replays are recorded separately.

Run from the worktree root. The public build passed with previously
existing unused-tactic warnings from `Eight.lean` and `Twelve.lean`.
The review and plate scripts passed the displayed strict settings.
The companion `FiniteSwitch.lean` and `SwitchSynthesis.lean` scripts
also passed with the common strict flags. The 20 review, 16 plate
and 12 companion finite-switch axiom queries reported only
`propext`, `Classical.choice` and `Quot.sound`.

```sh
set -e
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
check_lean() {
  caffeinate -i lake env lean -DwarningAsError=true -DautoImplicit=false \
    -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true "$@"
}
check_lean -Dlinter.mathlibStandardSet=true -Dlinter.style.longLine=true \
  -Dlinter.style.header=false -Dlinter.hashCommand=false scripts/reviews/SwitchReview.lean
check_lean --run scripts/plates/SwitchPlate.lean --check
check_lean scripts/tensor/FiniteSwitch.lean
check_lean scripts/tensor/SwitchSynthesis.lean
review_dir=$(mktemp -d .lake/switch-review.XXXXXXXX)
rsvg-convert notes/figures/tiling/switch.svg -o "$review_dir/switch.png"
```

## Integrated replay

The coordinator checked 224 public [library proofs](switch-synthesis-roots.txt)
from 40 files and 152 named [downstream proofs](switch-synthesis-scripts.txt)
from 20 scripts. All 376 names resolved and their proof bodies passed
Lean's default kernel on export. Only `propext`, `Classical.choice` and
`Quot.sound` appeared as axioms. All 4,654 project tests and 16 animation
checks passed. The [figure](switch-plate.md) reproduced byte for byte.

The following commands use the project's local dependencies. Run them
from the repository root.

```bash
bash <<'BASH'
set -eu
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
d=$(mktemp -d "$PWD/.lake/c26-review.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
lib=notes/proofs/switch-synthesis-roots.txt
scr=notes/proofs/switch-synthesis-scripts.txt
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
awk '$1 !~ /^(FiniteSwitch|StarCapacity|StarReview|StarTable|SwitchReview|SwitchSynthesis|SwitchPlate)$/' "$scr" > "$d/Shared.txt"
awk '$1 ~ /^(FiniteSwitch|StarCapacity|StarReview|StarTable|SwitchReview|SwitchSynthesis)$/' "$scr" > "$d/Switch.txt"
awk '$1 == "SwitchPlate"' "$scr" > "$d/Plate.txt"
for group in Shared Switch Plate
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
caffeinate -i lake env lean --run scripts/plates/SwitchPlate.lean --check
caffeinate -i lake test
BASH
```
