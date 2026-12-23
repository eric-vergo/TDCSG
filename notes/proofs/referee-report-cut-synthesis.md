# Independent review of affine cuts and register recovery

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Pass in the specified crossing menu.** I read the Lean definitions and
proofs, built `TDCSG` and checked the geometry, ranks and losses through
`import TDCSG` before reading the author scripts or reports. All eight
[review theorems](../../scripts/reviews/CutReview.lean) and the three author scripts
passed strict elaboration. The printed axioms were confined to `propext`,
`Classical.choice` and `Quot.sound`.

## What the physical ranks identify

1. **The allowed words.** For any placement, `unitReading_iff` detects a
   partition word exactly when its own summand has rank one on some
   admissible half-plane. With the [exact table](cut-synthesis.md),
   `supported_iff` therefore tests the support of an encoder. Each occupied
   string may use its own line. The test leaves the complex amplitudes free.
2. **Order of choice.** In `seven`, 28 sites in the fivefold orbit
   of zero at the necklace radius give 14 such words. The best lower bound across
   admissible cuts for one fixed term is 64. Choosing the term after seeing
   the cut gives the full rank 16,384 on each. In `dimension` the same
   support permits exactly the positive logical dimensions through three
   with recovery of every known singleton loss.
3. **Which labels matter.** For each row of a stable placement,
   `duplicate_profile` reverses a strict line. The selected subset changes
   while every term rank stays fixed. The [labelled ranks](cut-synthesis-rank.md)
   identify the term. Now choose one physical line per row (`exists_panel`).
   For every such choice, `anonymous_ranks` gives distinct complementary
   summands with the same multiset of ranks. Swapping the two halves of
   the table complements the row and preserves the mismatch count when
   the summand is also complemented. Each row contributes once.
   No distribution on lines is assumed.

## Five-site check

In `five`, erasing sites 0 and 1 makes `00000` and `11000` agree on the
survivors. The resulting off-diagonal logical entry is $1/2$, violating
the scalar compression test. Losing sites 2 and 4 still permits decoding.
The [plate proofs](capacity-plate.md) also distinguish the phase signal
of the first loss from the basis signal at sites 0 and 2.

I checked the [SVG](../figures/tiling/capacity.svg) byte for byte, rendered
it and inspected the labels and paths. A separate numerical replay from
the phase-zero point applied signed rotations about $-1$ and $1$ through
32 returns. It reproduced the ten sampled rows, the colors and all 130
plotted vertex occurrences within $10^{-6}$ SVG units per coordinate.
Projecting the four encoder strings onto each erased set and its complement
matched all 16 pairs of strings. The exact legality and vertices rest on
[Lean](../../scripts/plates/CapacityPlate.lean). These paths use the first radius,
whereas the affine placement uses the necklace radius.

## Scope of the nine comparisons

I compared the synthesis with the theorem statements and four prior reviews.

- [Dimensions](referee-report-dimensions.md) separates the oriented prefix
  menu, logical capacity and field-dependent Mahler tests. A redundant
  progression over one coefficient field may add conjugates over another.
- [Scales](referee-report-scales.md) requires the surviving crop before
  site selection. The phased mask estimate assumes uniform error over all
  translates. Neither supplies an orbit installation cost.
- [Itineraries](referee-report-itineraries.md) counts fixed sites on the
  two-sided smooth layer. In the hard disk tower the active seam cycle
  violates the routing graph. Placement above the sevenfold bound leaves
  a certificate at onset open.
- [Records](referee-report-records.md) distinguishes the contiguous golden
  factors from the strided code here. The returning probe bound uses
  supplied midpoint arrivals and counts idle letters as well as active ones.

A next test is to classify anonymous rank collisions after accounting for
complementation and reversal of the register order. Reversal exchanges
prefixes and suffixes, so it too preserves the rank multiset.

## Integrated replay

The coordinator checked 177 public [library proofs](cut-synthesis-roots.txt)
from 26 files and 123 named [downstream proofs](cut-synthesis-scripts.txt)
from 16 scripts. All 300 names resolved and their proof bodies passed
Lean's default kernel on export. Only `propext`, `Classical.choice` and
`Quot.sound` appeared as axioms. The scripts also check 8 unnamed
examples. A ninth unnamed example checks crop tolerance in the
library. The [figure](capacity-plate.md) reproduced byte for byte.
All 4,654 project tests and 16 animation checks passed.

The following commands use the project's local dependencies. Run them
from the repository root.

```bash
bash <<'BASH'
set -eu
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
d=$(mktemp -d "$PWD/.lake/c25-review.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
lib=notes/proofs/cut-synthesis-roots.txt
scr=notes/proofs/cut-synthesis-scripts.txt
awk 'BEGIN {print "import TDCSG"} {print "#check " $2; print "#print axioms " $2}' \
  "$lib" > "$d/Public.lean"
caffeinate -i lake env lean "$d/Public.lean"
caffeinate -i lake env leanexport TDCSG -- $(awk '{print $2}' "$lib") > "$d/Library.ndjson"
caffeinate -i lake env leanchecker --from-export "$d/Library.ndjson"

for m in $(awk '{print $1}' "$scr" | sort -u) SeparatedMasks
do
  caffeinate -i lake env lean -R scripts -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true -o "$d/$m.olean" scripts/*/"$m.lean"
done
awk '$1 !~ /^(CutReview|CutSynthesis|CutSynthesisRank|CapacityPlate)$/' "$scr" > "$d/Shared.txt"
awk '$1 == "CutReview" || $1 == "CutSynthesis" || $1 == "CutSynthesisRank"' "$scr" > "$d/Synthesis.txt"
awk '$1 == "CapacityPlate"' "$scr" > "$d/Plate.txt"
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
caffeinate -i lake env lean --run scripts/plates/CapacityPlate.lean --check
caffeinate -i lake test
BASH
```
