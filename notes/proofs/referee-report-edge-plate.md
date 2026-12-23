# Independent review of edge transcripts and the one-chart plate

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

I inspected the definitions and proofs, rebuilt the public library, ran
fresh checks through `import TDCSG` and rendered the plate before reading
the [edge](walls-edge-transcripts.md) and [chart](one-chart-code.md) notes.
The checked mathematical claims agree with both notes.

## Edge transcripts

`Scan.OffRims.eventually_same` controls every signed word up to the
chosen depth. At each prefix, earlier matching bits preserve the
distance between starting points under the actual action, including
idle turns. The next bit is locally constant away from its rim.
`offRims_of_not_isIntegral` excludes every such rim in the zero orbit
when the squared radius is algebraically nonintegral. Radius $5/2$
satisfies that hypothesis. The radius-one control in
[EdgeTranscript.lean](../../scripts/walls/EdgeTranscript.lean) changes the
first bit with arbitrarily small positive shifts.

`eventually_penrose_edge_transport` fixes the radius and crop, then
works at every sufficiently deep scale. For a directed edge there it
chooses an all-active word before the record depth is prescribed.
Every sufficiently far shift in the golden sequence then reproduces
the prescribed bounded record and reuses that word. The common shift
preserves displacement and both endpoints avoid the entire scaled
vertex set. `placed_penrose_edges` reads the four sides from the carrier
of a Mathlib placement. `exists_placed_edge_at_five_halves` supplies
such a placement through zero in either one-sided tiling.
[Transport theorem](../../TDCSG/Walls/EdgeTranscript.lean) ·
[Placements](../../TDCSG/Walls/EdgeTranscriptAdaptive.lean)

`Halts.exists_depth` bounds the depth for the actual finite run by the
largest queried word length plus one, or zero for a run with no
queries. `Halts.exists_off_target` preserves the decision and
displacement for arbitrarily close unused competitors. Each run
can have its own shift cutoff. The rule receives a history of bits
from signed words queried at one endpoint at a time. The result
concerns finite runs on those observations.
`transported_acceptance` uses an accepting two-probe run on a distinct
side of an actual placed rhomb and verifies that a nearby unused pair
shares its nonempty transport word. `probeRule_rejects` checks the
first-bit rejection branch.
[Adaptive interface](../../TDCSG/Walls/EdgeTranscriptAdaptive.lean) ·
[Independent checks](../../scripts/reviews/EdgePlateReview.lean)

## One-chart plate

At radius three, `strict_offsets` verifies all eight plotted ideal
offsets, with strict seed eligibility and strict hits or misses.
`boundary_offset` verifies a closed hit at the excluded strict
boundary. The shifted disk unions in the physical drawing show
the ideal tests. `OneChart.repeated` gives the fixed distinct internal
addresses and relatively dense registered shifts. The seed sign is
$-2P(b)$. `distinct_registered_seeds` verifies different physical
seeds in the same orbit for the empty row and the middle-class-only
row at those same addresses. The choice of rows and coherent
amplitudes is external to the chart.
[Plate generator](../../scripts/plates/OneChartPlate.lean) ·
[Registered shifts](../../TDCSG/Tiling/OneChart.lean)

`TripleCode.recoverable_iff` requires an untouched class and a
survivor in each class for a known erasure. `four_erasures` gives
opposite outcomes for two four-site losses, both with a survivor
in every class. `enumerate_erasures` and `recoverable_total` verify
the displayed counts $1,9,36,54,27,0,0,0,0,0$ and total $127$ out of
$512$. I inspected the rendered SVG at its native size. The eight
labels, three example losses and count bars are legible, and the
regenerated SVG matches the repository copy byte for byte.
[Recovery theorem](../../TDCSG/Tiling/TripleCode.lean) ·
[Paired SVG](../figures/tiling/one-chart.svg)

## Reproduction

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
caffeinate -i lake env lean scripts/walls/EdgeTranscript.lean
caffeinate -i lake env lean scripts/reviews/EdgePlateReview.lean
caffeinate -i lake env lean --run scripts/plates/OneChartPlate.lean --check
```

I also compiled the affected edge and chart modules and the Walls,
Tiling and TDCSG entry points into a fresh scratch overlay. The
downstream checks and the plate replay passed there. Every printed
axiom check used only `propext`, `Classical.choice` and `Quot.sound`.
