# Independent review of chart registration and patch frequencies

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [registration](walls-chart-margin.md) and [frequency](walls-patch-frequency.md)
claims pass independent Lean checks. A pair can identify the exceptional
orbit at four even though its limiting fraction is zero. Write $R$ for the
first fivefold infinite-orbit radius.
The following [controls](../../scripts/reviews/ChartPatchReview.lean) use the public import
`TDCSG` in the namespace `TDCSG.ChartPatchReview`.

1. **Registration.** Fix the scale and orientation, $R<a\le s\le r\le b$ and
   eligible seeds. For $N\ge C(a,b)$ and $2(r+s+2)\varepsilon<\sqrt5$, `noisy_exclusion`
   finds an unmatched source site for every proposed translation whenever
   $r-s>C/N$. The witness may depend on the translation. This uses
   `ChartMargin.noisy_chart_bound` from chart $i$ at $r$ to chart zero at $s$.
   Covering every true source site in the disk bounds the radius gap
   plus physical endpoint error by $C/N$ for an existential constant $C$.
   With both seeds on the boundary, `tip_registration` and
   `calibrated_tips` check the sign. The readings $0,-5$ from seed $5$
   match translated chart zero of seed $-5$ to within $1/16$ exactly when
   the proposed translation is within $1/16$ of $-5$. The motion test in
   [ChartMargin](../../scripts/walls/ChartMargin.lean) keeps one translation across
   arbitrarily large crops and requires strict slack at the motion radius.
2. **Counting.** `tip_crop` gives rate one for the radius-zero crop at
   the origin in chart zero from seed $5$ at radius $4$. Clipping the sample
   before testing the pair removes the hit. The denominator counts occupied
   anchors. `anchor_normalization` proves positivity and singleton rate one
   uniformly for all sufficiently large crops at all $r\ge a>R$.
   `vacancy_partition` checks that complementary tests in independently
   centred charts sum to one in the limit. The general
   `uniform_exact_patch_frequency` fixes the radius and both finite
   weight-zero patterns, with zero among the occupied offsets.
3. **Support.** For a finite pattern of occupied weight-zero offsets
   containing zero, a placement at $s<r$ with $r>R$ gives limiting fraction
   at least $((r-s)/(r+1))^2$ by `placement_lower_bound`. The placement
   body contains a disk of radius $r-s$ since the threshold is
   1-Lipschitz. The full window fits inside radius $r+1$. For each fixed
   $R<r<s$, `support_gap` turns
   `pair_frequency_separates` into an eventual positive gap between
   measured fractions, uniform over both seeds, charts and centres.
   In `hidden_support`, all five registered crops agree at crop
   radius $N\ge1$ for $4$ and $4+1/(1000N^2)$ despite different marker support.

The lower bound concerns the limit. The explicit crop size needed for the
frequency gap and the optimal registration exponent are unresolved here.
A useful next test is to bound the area near the finitely many boundary
circles and balance that error against the annulus lost in rounding.

## Source checks

[Koivusalo and Walton I, §2](https://arxiv.org/pdf/1907.13382#page=7)
uses open acceptance domains. [Part II, Theorem 5.8](https://arxiv.org/pdf/2012.00591#page=32)
gives a density conclusion under a Diophantine hypothesis. Here
`exists_margin` and `StarMeter.rounding` handle the circular geometry and
arbitrary crop centres directly. [Richard, Theorem 1](https://arxiv.org/pdf/math-ph/0302049#page=4)
states Schlottmann’s formula uniformly in both translations. The lattice
factor cancels in ratios. [Moody, Theorem 1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2304DD08EC0AD970DEF94D7C180C4752/S0008439500015630a.pdf/uniform-distribution-in-model-sets.pdf#page=4)
gives almost-sure density for relatively compact measurable windows and
covers all translates for null boundary along the specified averaging
sequence.

## Replay

From a checkout with built dependencies, regenerate the ten modules, both
public imports and all three scripts in a fresh overlay. The axiom audit
of 39 library theorems and 28 controls found only `propext`,
`Classical.choice` and `Quot.sound`.

```zsh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake env zsh -eu <<'SH'
out=$(mktemp -d "$PWD/.lake/chartpatch-replay.XXXXXXXX")
trap 'find "$out" -depth -delete' EXIT
lib="$PWD/.lake/build/lib/lean"
mkdir -p "$out"/{TDCSG/Walls,scripts/walls,scripts/reviews}
for f in "$lib"/TDCSG/* "$lib"/TDCSG/Walls/*; do
  rel=${f#$lib/}
  case $rel in
    TDCSG/Walls|TDCSG/Walls.*|TDCSG/Walls/ChartMargin*|TDCSG/Walls/PatchFrequency*) continue ;;
  esac
  [[ -d $f || $f == *.olean || $f == *.olean.private || $f == *.olean.server || $f == *.ir ]] || continue
  ln -s "$f" "$out/$rel"
done
export LEAN_PATH="$out:${LEAN_PATH//$lib:/}"
opts=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -R .)
for m in TDCSG/Walls/{ChartMarginPatch,ChartMarginUniform,ChartMarginInverse,ChartMarginNoise,ChartMargin} \
  TDCSG/Walls/{PatchFrequencyBasic,PatchFrequencyUniform,PatchFrequencyAverage,PatchFrequencyWindow,PatchFrequency} \
  TDCSG/Walls TDCSG scripts/walls/{ChartMargin,PatchFrequency} scripts/reviews/ChartPatchReview; do
  lean "${opts[@]}" -o "$out/$m.olean" "$m.lean"
done
{
  print -l 'import TDCSG' 'import scripts.walls.ChartMargin' 'import scripts.walls.PatchFrequency' 'import scripts.reviews.ChartPatchReview'
  awk '/^namespace TDCSG\./ {ns=$2} /^theorem / {print "#print axioms " ns "." $2}' \
    TDCSG/Walls/{ChartMargin*,PatchFrequency*}.lean scripts/*/{ChartMargin,PatchFrequency,ChartPatchReview}.lean
} | lean "${opts[@]}" --stdin
SH
```
