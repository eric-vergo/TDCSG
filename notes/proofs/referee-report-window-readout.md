# Independent review of finite window readout

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The finite-menu, adaptive-parity and two-site results agree with the Lean
sources and the replayed examples. The two experiments have different
guarantees. The parity decision returns the correct bit on every input.
At radii four and five, the two-site conjunction certifies letter one
when it hits, and either basis letter can miss.

## What the proofs establish

- **Identification and erasure.** Above the first fivefold critical
  radius, `eq_of_row_sdiff_eq` identifies the radius and physical
  offset of an aligned row when the known erased set has arbitrarily
  large holes. `exists_strict_menu_outside` separates a compact set of
  distinct parameter pairs by tests with strict opposite signs. The
  compact sets used by `exists_decoder` are the closed amplitude
  supports, tagged by their radius. The same menu decodes every letter
  on its entire support in every sector, with no sector as side
  information. The general translated-chart theorem `recover`
  identifies the chart, radius and physical orbit. [Row identification](walls-orbit-row.md) ·
  [Finite decoder](../../TDCSG/Physics/ObservationMenuDecoder.lean)
- **Encoding and privacy.** In `realize` the input isometry for the
  prescribed measurement is chosen before any allowed erasure.
  In `universal`, any given array of distinct radii above the first
  threshold admits a single code, then one menu and one outcome map
  per allowed erasure, then the square-root input isometry for each
  requested measurement. The identity holds on all matrix entries.
  `private_encoder` gives scalar compression of every one-site
  projection and of each sector projection separately, with the same
  scalars for every input isometry. The events and their matrix entries
  specify the effects of the measurement. [Universal readout](physics-observation-menu.md)
- **Adaptive cost.** At radius `√(17/2)` the six observations are
  distinct translates of chart zero of one infinite orbit. Their
  physical offsets span less than two. The three exact
  `ℤ[√5]` probe strings are `011100`, `001000` and `000001`. The
  probes lie strictly inside internal radius nine. The fixed-pair
  lower bound allows any two internal sites and any decoding rule.
  A horizontal disk slice consists of two equal intervals translated
  by two, and the span bound limits each site's answer to two changes.
  Parity changes at all five adjacent edges. Two adaptive queries
  and three fixed queries attain the respective minima. [Adaptive readout](walls-adaptive-readout.md)
- **Two-site probability.** For a swapped code with distinct
  radii `r < s`, `joint_eq` gives the exact joint probability as
  overlap area divided by the sum of the two window areas. At
  displacement ten and radii four and five the false overlap is
  the singleton at five. The true overlap contains the disk of
  radius one half at nine halves. The resulting `1/328` is a
  lower bound. At radii four and fourteen the true joint
  probability equals the occupied-origin probability. In general,
  `joint_small` gives that equality for the true letter and a
  strict decrease for the false letter at every nonzero physical
  displacement of norm at most `s - r`. `exists_distant_exclusion`
  uses the strict-window closure and the finite exceptional
  boundary to obtain zero probability on the false letter and
  positive probability on the true letter. The first probe stays
  at the origin and the second can have arbitrarily large internal
  norm. `not_restores_four_five` treats the receiver isometry when
  the environment holds the copied conjunction bit. The
  receiver-plus-flag map is isometric before the flag is discarded.
  [Two-site readout](physics-two-sites.md)

## Fresh controls through the public import

All declarations below are in `TDCSG.WindowReadoutReview`.
[Lean script](../../scripts/reviews/WindowReadoutReview.lean)

- `joint_measurement` concatenates menus from the same encoder
  and erasure. Compressing the simultaneous event gives positive
  normalized effects with the original operator marginals. It does
  not require privacy or an assumption on the erasure set.
  `shared_input_iff_joint_povm` proves the converse for any fixed
  product-indexed code. A joint POVM yields one private input
  isometry for both measurements and all allowed erasures by
  deterministic postprocessing. A shared encoder yields a joint
  POVM already at the empty erasure. With nonempty finite outcome
  sets and input, `exists_code` supplies this construction on any
  prescribed set of `|α||β||κ|` distinct above-critical radii.
- `card_bound_of_nontrivial_bit` proves `2 * card ι ≤ 2^n` for an
  exact support decoder with `n` sites when one menu bit has common
  probability strictly between zero and one. Every letter must
  realize a different word for each value of that bit.
- `deep_small_and_exclusion` supplies one actual swapped code at
  every pair of distinct above-critical radii. At each prescribed
  internal depth it gives a weight-zero label of nonzero physical
  displacement smaller than the radius gap, and a separate
  weight-zero label with one-sided exclusion. `nondegenerate_four_five`
  checks code existence with nonzero translation and both origin
  outcomes possible in the four-and-five example.
- `distinct_fixed_pair_collision` produces opposite-parity inputs
  with the same two fixed answers and different full observations.

## Replay and limits

I rebuilt the five `ObservationMenu` modules, three `TwoSites` modules,
three `AdaptiveReadout` modules, `TDCSG.Physics`, `TDCSG.Walls` and
`TDCSG` from source in a private overlay over the existing dependencies.
The source build and fresh controls preceded the prose review. I then
replayed `OrbitRow.lean`, `ObservationMenu.lean`, `AdaptiveReadout.lean`
and `TwoSites.lean` against that overlay. All printed axiom dependencies
were `propext`, `Classical.choice` and `Quot.sound`. The plate replay
checked the six exact crop counts `173, 177, 173, 178, 165, 167`,
all 18 probe answers, all six decisions, and the two nested crop
counts `298, 441`. Both SVG files matched the generated
bytes. [Plate and generator](window-plates.md)

A checkout with current imports can reproduce the downstream checks.

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
for script in OrbitRow ObservationMenu AdaptiveReadout TwoSites WindowReadoutReview; do
  caffeinate -i lake env lean scripts/*/"$script.lean"
done
caffeinate -i lake env lean --run scripts/plates/WindowPlate.lean --check
```

The [physics overview](../physics.md), [walls overview](../walls.md)
and [routing guide](../planning/research-agents.md) preserve the distinction
between erasing access to coordinates, coherently copying a flag,
and reading a finite measurement. When describing the distant
construction, the conclusive event is the double hit.

The optimum finite-menu size, the minimum number of radii for a
shared encoder, and two-site leakage for arbitrary encoders remain
outside these checks. The swapped-code exclusion theorem keeps the
origin and provides no general guarantee that both probes avoid an
arbitrary erasure or a uniform lower bound on their hit probability.
The review used Lean source elaboration and downstream axiom checks.
Direct default-kernel replay is a separate integration check.
