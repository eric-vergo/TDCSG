# Referee report on the fivefold inverse synthesis

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

I independently checked cycle 20 from `3811f92` through `49a0d16`. I inspected
the Lean definitions, statements and proofs, built the public library and
ran fresh controls through `import TDCSG` before reading the
[synthesis](inverse-synthesis.md) and the six specialist reviews. The
claims agree with the checked hypotheses.

## Two observations of an infinite orbit

* **Physical plane.** For closed fivefold orbits at $r<s$, the closure of
  the smaller orbit thickened by $s-r$ lies in the accumulation set of
  the larger. The smaller radius may be critical. The proof only uses
  `common_limits` at the larger radius. At criticality the strict sublevel
  is empty and an infinite orbit still has an accumulation point.
  `radiusOfWidth_orbit` needs one fixed unit functional. The
  [deletion and direction tests](../../scripts/reviews/BoundaryPolesReview.lean)
  show that any finite deletion is allowed, while changing direction
  can hide a full unit of radius.
* **Internal plane.** `StarModel.sample` uses actual orbit membership.
  The reverse threshold test and finiteness of contact labels require
  $r>R$, where $R$ is the first infinite radius. Above $R$ the strict
  component is cofinite within the given orbit. `StarMeter.separation`
  uses just the forward threshold implication at the lower radius.
  Rounding two endpoints of a longer physical chord gives a persistent
  squared distance in every sufficiently large crop at the higher
  radius. The product gap of five separates it from the entire lower
  record. I checked recovery with the lower orbit at $R$.
* **Combining measurements.** Take two candidates fitting the same
  nonempty bounded record from complete nonempty crops of calibrated
  radius $N\ge1$, with squared-distance error $\epsilon$ satisfying
  $2\epsilon(1+\max(r,s))^2<5$. If the corresponding full orbit widths
  in one fixed unit direction are also within $\eta$ of one common
  reading, I obtained $|s-r|\le\min(C/N,\eta)$ in Lean from
  `estimate_bounds` and `radius_dist_le_of_orbit_width`. The seeds for
  the two observations may differ. The constant is existential.
  [Internal inverse review](referee-report-star-inverse.md)
* **What the measurements lose.** At $(18+\varphi)/4$ my joint control
  gives a repetitive chart with the same squared internal distances
  as the exceptional chart, yet missing every translate of a three-site
  subset. Their full physical orbits agree in width in the prescribed
  direction.
  The proof combines `width_orbit_eq`, `pair_recurrence` and
  `pair_gap`. A putative copy in a repetitive chart would transfer
  back with bounded gaps by `relativelyDense_copies`, contradicting
  uniqueness. The [directed-pair test](../../scripts/reviews/StarInverseReview.lean)
  identifies the particular triangle and even matches all directed
  differences. `simultaneous_crops` permits a larger radius chosen
  after the crop size. It gives no matching lower bound of order $1/N$.

A next test is to bound the first new threshold among the labels in
these five crops as $N$ grows. For a code based on occupied sites, a
pair record loses the common anchor. An erasure claim would still need
a specified observation channel and a test of coherence.

## Checks across the other directions

* **Rank and graph readings.** At order seven I checked that a dense
  integer span can have a positive paired-shift gap at each irrational
  slope. Realization by actual critical shifts remains open.
  `firstRadius_trichotomy` forces eventual rank four without a real
  cubic line if both algebraicity and all-phase placement fail.
  In `graph_collision_iff_residual` the triple is unordered, rational
  and of zero total, and the reference invariant is $-192$. I checked
  that the residual systems are excluded given `ProgressionTheorem`
  and `SquareTheorem`. These are explicit assumptions in Lean.
  The Darmon–Merel application is a written argument. At zero invariant
  a missing colour leaves no gap at any degree by `missing_gap`.
  [Rank and fibre review](referee-report-fibre-cubic.md)
* **Series values.** The algebraic-value criterion needs $b\ge2$,
  a rational summand vanishing at zero and algebraic $0<x<1$.
  The height constant precedes the degree and polynomial choices.
  The eventual cutoff may depend on the polynomial. I checked
  transcendence and finite hits of every nonzero polynomial for
  summand $X$ at base three. `transcendental_threshold` is unconditional.
  The ordinary reading there recovers a row up to global conjugation
  while levels 5 and 25 can coincide.
  [Series review](referee-report-mahler.md)
* **Composition and word cost.** `Tree.spanning_iff` needs a spanning
  tree of at least two cycles. The transfer converse requires complete
  fibres. I combined `SpinSection.hinge` and `Hinge.ten` on the same
  nine-site register. Composition on registered spinors imposes no
  length limit. Covering all 256 masks for the two swaps at eleven
  signed blocks requires ten routes. The positional minimum for
  individual turns is twelve. The even-$m$ family has a written proof.
  I reran the construction at $m=2,4,6$ and the independent search
  giving 45 normalized shortest spellings on nine sites.
  [Spin and route review](referee-report-route-spectrum.md)
* **Common motion.** I checked simultaneous density from $1,-1$ with
  left profile $f(r)=\sqrt2 r$, right threshold $\sqrt2$, order three,
  multiplier and width both $-1$. A centred antipodal pair has dense
  nonresonant sweep angles exactly for irrational multiplier divided by
  order. A persistent relation during that sweep still permits density
  under common forward words. No word-length bound follows.
  [Width and motion review](referee-report-boundary-poles.md)
* **Joint decoding.** The 27-row experiment uses normalized route
  amplitudes, unit pure markers and complete finite decoders. The loss
  is entanglement infidelity on the maximally mixed ten-dimensional
  input. I checked attainment strictly below the single-mode minimum
  for positive marker error. `attain_iff` gives uniqueness of the
  absolute amplitudes within the two real unit pairs, leaving decoder
  uniqueness and the optimum over arbitrary isometries separate.
  [Decoder review](referee-report-marker-control.md)

## Verification

`lake build TDCSG` passed with existing unused-tactic warnings in
`CriticalRadius/Eight` and `Twelve`. All 78 new modules are reachable by
public imports. `lake test` passed 4,654 checks and all 16 animations
with no labels closer than three pixels.

I exported all 452 [library roots](inverse-synthesis-roots.txt) and
separately ten fresh downstream controls. Lean's default kernel accepted
both exports. I used `lake check --from-export` with
`--inadvisably-no-sandbox` on macOS. This checks the local exports
without build isolation. I ran all 23 changed scripts and matched the
168 [script roots](inverse-synthesis-scripts.txt) to the coordinator's
accepted exports and axiom logs, including the final Mahler review.
I checked the named theorem records for proof values in every batch.
Only `propext`, `Classical.choice` and `Quot.sound` appeared as axioms.

The [two plates](inverse-plates.md) reproduced byte for byte and both
rendered legibly. I independently enumerated the weight-zero labels
using integer arithmetic in $\mathbb Z[\sqrt5]$, checked every plotted
label and disk colour, and compared positions with the internal
projection. The crops contained 370 and 551 sites. The directed sides
of the triangle had 13, 13 and 69 copies, with one joint placement.
Those counts are executable checks. The uniqueness in the entire
charts is proved in Lean.

I parsed the eleven role TOMLs, checked routing across ten directions,
and checked local links and anchors in the 30 changed Markdown files.
`git diff --check` passed.

## Reproduction

Run from the repository root with the pinned Lean toolchain. The direct
kernel commands below retain the proof bodies of the named roots.

~~~sh
set -eu
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
caffeinate -i lake test
d=$(mktemp -d "$PWD/.lake/inverse-review.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
lib=notes/proofs/inverse-synthesis-roots.txt
scr=notes/proofs/inverse-synthesis-scripts.txt
awk 'BEGIN {print "import TDCSG"} {print "#print axioms " $2}' "$lib" > "$d/Public.lean"
caffeinate -i lake env lean "$d/Public.lean"
caffeinate -i lake env leanexport TDCSG -- $(awk '{print $2}' "$lib") > "$d/Library.ndjson"
caffeinate -i lake env leanchecker --from-export "$d/Library.ndjson"

for m in $(awk '!seen[$1]++ {print $1}' "$scr")
do
  caffeinate -i lake env lean -R scripts -o "$d/$m.olean" scripts/*/"$m.lean"
  awk -v m="$m" 'BEGIN {print "import " m} $1==m {print "#print axioms " $2}' \
    "$scr" > "$d/Check.lean"
  caffeinate -i lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean "$1/Check.lean"' sh "$d"
  caffeinate -i lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec leanexport "$@"' \
    sh "$d" "$m" -- $(awk -v m="$m" '$1==m {print $2}' "$scr") > "$d/$m.ndjson"
  caffeinate -i lake env leanchecker --from-export "$d/$m.ndjson"
  rm "$d/$m.ndjson"
done
caffeinate -i lake env lean --run scripts/physics/SpinSection.lean
caffeinate -i lake env lean --run scripts/reviews/RouteReview.lean
caffeinate -i lake env lean --run scripts/plates/InversePlate.lean --check
for m in fivefold-pair fivefold-triangle
do
  rsvg-convert -o "$d/$m.png" "notes/figures/physics/$m.svg"
done
~~~
