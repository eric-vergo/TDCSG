# Independent review of the common table and sampled path

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Verdict.** The [synthesis](pattern-synthesis.md) and [eight-row
experiment](sample-plate.md) agree with the checked Lean statements.
The same ordered bits occur in all three experiments. Their costs,
radii and interpretations differ.

## Independent tests

I read the definitions, hypotheses and proofs, rebuilt `TDCSG` and
tested its public import before reading the authors' scripts and reports.
The [fresh proofs](../../scripts/reviews/PatternReview.lean) include the following
checks.

- **Which starts work?** In [`fivefold`](../../TDCSG/Tiling/PatternSynthesisStride.lean)
  choose the positive stride after fixing $m>0$ and before specifying
  a return cutoff. Only the starts need to change with the cutoff.
  [`one_path`](../../scripts/tiling/PatternSynthesis.lean) bounds all tapped
  indices by a single legal prefix length in returns. In
  `no_periodic_tail` choosing $m=p$ beyond a proposed transient would
  require $2p$ distinct starts modulo a positive period $p$.
  At zero taps the empty pattern alone violates the $2m$ bound.
- **Which periods are possible?** In `block_cycle` repeat $m$ zeros
  followed by $m$ ones. Consecutive taps from $2m-i$ give row $i$
  for every $m>0$, and $2m$ is the least positive period.
  At equality the last column forces half the period to be ones.
  For mechanical bits with slope in $[0,1]$ every adjacent pair sum
  lies on the same side of one. Its average is one, forcing alternation.
  Thus [`Reads.mechanical_period`](../../TDCSG/Tiling/PatternSynthesisPeriod.lean)
  and `least_period` give minimum $2m+1$ for $m\ge2$ over slopes,
  intercepts, starts and common strides. The checks `alternating_control`
  and `nine_cycle` give period two at one tap and minimum nine for
  the four-tap control of slope $4/9$.
- **Who knows the excluded set?** At the fivefold necklace radius a
  single forbidden site can defeat any previously chosen four-site
  list (`hit_list`). With that site disclosed, `budgets` checks four
  installed sites and three reads. Three sites fail even with eight
  reads and two reads fail even with eight sites. In `plate_tree`
  one depth-three tree works throughout all eight closed packets
  and on the sampled bits relabeled as membership at its sites.
  [`Installed.depth_iff`](../../TDCSG/Tiling/PatternSynthesis.lean)
  keeps the installation fixed across feasible depths. The positive
  packet radius includes each center in the test.

## Reading the figure

The [plate](../figures/tiling/sample-table.svg) passed the generator's
byte comparison. I rendered it and separately checked the SVG text,
highlighted rows, all 14 edge labels and eight paths through the tree.
For integer $n\ge0$ I computed the golden prefix counts by taking
the integer square root of $5n^2$, subtracting $n$ and dividing by
two with rounding down. The resulting differences match the timeline,
the rows at offsets $0,2,5,7$ and the chart in order $7,2,5,0$.
The period-thirteen control $8/13$ agrees through index 32 and first
differs at index 33.

The sixteen returns take 89 letters (`letters`). Legality uses closed
disk tests at each letter. It imposes no loop condition. For these
irregular taps `full` and `plate_languages` show that the two slopes
give identical sets of rows as the intercept ranges over the reals.
Their chronological records at phase zero differ.
The [encoder](../../TDCSG/Tiling/SampleTable.lean)
uses exactly the even rows in the original tap order (`plate_support`).
The displayed amplitudes require external preparation. Reading the
tree can reveal the logical bit.

## Scope across the nine directions

- **2, 4 and 11.** The [registered tests](adaptive-rows.md) use chart
  zero at $r\ge2\sqrt{4-\sqrt5}$. The return path uses the smaller
  first radius. Selecting [four taps](factor-leak.md) permits distance
  two. For a code on consecutive bits at one slope the
  [probability gap](factor-quantitative.md) is at least $2/[n(n+1)]$
  for a site and orthonormal pair chosen within the given logical
  coordinate plane before the decoder. The corresponding Bell failure
  is at least $1/[n(n+1)]^2$. The [capacity question](../planning/physics-directions.md)
  remains open here.
- **3 and 10.** For a single term in the specified tensor expansion,
  the two shared cuts give optimal worst fraction
  $4^{-\lceil t/2\rceil}$. Independent cuts give $4^{-t}$. These
  compare ranks before multiplication by the number of terms. The
  base-32 progression $1+5j$ determines chain totals through degrees
  1, 3 and 15 for complex, real and rational coefficients respectively
  with the stated degree-dependent samples and zero constant coefficient.
  [Sampling review](referee-report-samples.md)
- **7 and 8.** For summable signals with a uniform residual bound,
  dominance gives sharp cubic constant one. Three distinct equal-modulus
  taps give constant three, or two when none is a midpoint. In the
  smooth example logarithmic length suffices for separating the specified
  pair to a fixed distance. The inverse-distance lower bound concerns
  a pure run. [Cost review](referee-report-costs.md)
- **1 and 9.** The open stability ball of radius $1/[550(L+N+1)^2]$
  assumes arrival from zero in at most $L$ letters at radius $5/2$
  and observations through depth $N$. Matching competitors may have
  unbounded arrival cost. The sevenfold algebraicity implication
  requires a legal interval cover with no nonempty zero sum at the
  first radius. The three-step example needs radius above $2.61$,
  even allowing the cuts to move. [Geometry review](referee-report-geometry-cost.md)

A next test is to fix the golden slope and tap order, minimize the
prefix length in letters, and compare the surviving spatial crop under
a specified bound on the location of a hole in the forbidden set.
The read count alone controls neither cost.

## Reproduction

I matched the [library manifest](pattern-synthesis-roots.txt) to 179
public proofs in 29 files and the [script manifest](pattern-synthesis-scripts.txt)
to 86 named proofs in 13 files. All library names resolved through
`import TDCSG`. The axiom checks used only `propext`, `Classical.choice`
and `Quot.sound`. I independently replayed the 21 named proofs from
`PatternSynthesis`, `PatternReview` and `SamplePlate` in Lean's default
kernel. The coordinator verified all 265 named proofs by kernel replay.
The separate `CrossingPower` and `MaskEqual` scripts passed
strict elaboration of 17 unnamed examples. The nine completed specialist
turns and launch counts agree with the ledger.

Run this block from the repository root. The temporary directory holds
only local replay artifacts.

```bash
bash <<'BASH'
set -eu
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
d=$(mktemp -d "$PWD/.lake/c24-review.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
lib=notes/proofs/pattern-synthesis-roots.txt
scr=notes/proofs/pattern-synthesis-scripts.txt
awk 'BEGIN {print "import TDCSG"} {print "#check " $2; print "#print axioms " $2}' \
  "$lib" > "$d/Public.lean"
caffeinate -i lake env lean "$d/Public.lean"
caffeinate -i lake env leanexport TDCSG -- $(awk '{print $2}' "$lib") > "$d/Library.ndjson"
caffeinate -i lake env leanchecker --from-export "$d/Library.ndjson"

for m in $(awk '{print $1}' "$scr" | sort -u) CrossingPower MaskEqual
do
  caffeinate -i lake env lean -R scripts -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true -o "$d/$m.olean" scripts/*/"$m.lean"
done
awk '$1 !~ /^(PatternReview|PatternSynthesis|SamplePlate)$/' "$scr" > "$d/Shared.txt"
awk '$1 == "PatternReview" || $1 == "PatternSynthesis"' "$scr" > "$d/Pattern.txt"
awk '$1 == "SamplePlate"' "$scr" > "$d/Plate.txt"
for group in Shared Pattern Plate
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
caffeinate -i lake env lean --run scripts/plates/SamplePlate.lean --check
BASH
```
