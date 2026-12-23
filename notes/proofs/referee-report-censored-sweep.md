# Independent review of censored sweeps

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The Lean proof and the revised proof note agree. The exact planar criterion
is infinitely many retained sites outside every affine line. For each
positive width the bank can be fixed before the walk and initial mask,
and the layout and code may be chosen anew at each width. Robustness
against every finite-line censor requires the stronger condition that the
original set have no finite line cover. [Proof note](censored-sweep.md)

## Downstream checks

I inspected the production declarations and proofs, rebuilt `TDCSG`, and
type-checked these four statements before proving them through
`import TDCSG`. I then read the author script and proof note, the generalist
and quasicrystal briefs, and the C28 entries in the research and physics
indices. [Independent Lean checks](../../scripts/reviews/CensoredSweepReview.lean)

1. `two_parallel_rows` proves all positive-width banks on two horizontal
   lines by checking the off-line condition directly, including zero
   directions. The two lines furnish a finite cover. Deleting one line
   blocks even dimension two.
2. `necklace_threshold_crop` uses the actual fivefold necklace point. Its
   own threshold is strictly above onset because its orbit at onset is
   finite. At its own threshold, every positive-radius central crop
   punctured at zero fits every dimension $k\ge2$ at width $2k$.
3. `punctured_crop_shared_scale` fixes the orbit of zero at the onset
   radius plus one. Every positive-radius central crop with zero removed
   admits a qubit at width four and has one infinite line section that
   cannot itself carry a qubit. At every sufficiently fine scale all three
   endpoints survive on that line and differ from the anchor. One length
   coefficient and one quadratic-estimate constant work across the crop
   radii. The doubled displacement fails the estimate for strict triangles.
4. `countable_censor_erases` exhibits a countable censor that erases the
   entire infinite orbit in check 3. The uncensored positive central crops
   of that orbit all have unbounded capacity. The erasing censor has
   closure with nonempty interior.

## Scope

The planar proof chooses two lists whose fixed secants miss all but finitely
many final entries. The ultrafilter stage retains this fact through
homogeneous selection, and the four-index argument eliminates both remaining
zero signs. The site count and the width bound quantify over distinct
physical sites. [Planar proof](../../TDCSG/Tensor/CensoredSweep.lean)

The central crop uses strict slack above the global fivefold onset and
works at equality with a larger threshold of the selected seed. The
golden construction chooses an anchor outside the closure of the censor.
Its word length coefficient depends only on the disk radius, and the
scale cutoff may depend on the anchor, crop radius and censor. The word
length is measured from the anchor, and only endpoints are required to
survive. The quadratic estimates are comparisons for signals on the plane
at the displayed displacements. The revised proof note includes the
dimension restriction after deleting a row and the dependence of the
cutoff on crop radius. [Crop proof](../../TDCSG/Tensor/CensoredSweepOrbit.lean)
[Displacement proof](../../TDCSG/Tensor/CensoredSweepGolden.lean)

The crop at global onset, width bounds for finite-depth photographs, cost
from the initial seed to the anchor, and paths through retained sites
remain outside these results.

## Replay

Both scripts passed with warnings treated as errors. The four independent
declarations and all twenty declarations checked by the author script
depend only on `propext`, `Classical.choice` and `Quot.sound`. The library build
completed with replayed unused-tactic warnings in the existing order-eight
and order-twelve files. [Author Lean checks](../../scripts/tensor/CensoredSweep.lean)

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
for script in scripts/reviews/CensoredSweepReview.lean scripts/tensor/CensoredSweep.lean; do
  env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
    -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true "$script" || exit 1
done
```
