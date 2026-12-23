# Independent checks of the fivefold limits and lenses

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

I checked the definitions, hypotheses and proofs, built the nine scoped
Lean modules and ran new theorems through `import TDCSG`. The
geometry and the quantifiers agree with the proof guides. The checks
below use $R=\mathrm{criticalRadius}(5)$ and
$T(c)=\mathrm{seedThreshold}(5,c)$.

- **Infinite orbits.** For any cutoff above $R$, `two_tests` uses
  the same finite family in both the closed and strict tests.
  `cofinite_strict` gives one infinite strict component with finite
  complement in each infinite closed orbit. `common_limits` and
  `seed_limits` identify the same accumulation set on both sides.
  `near_zero_in_both_derived_sets` checks that this set contains
  the open ball of radius $r-R$ about zero. The finite residual
  checked by `isolated_infinite_seeds_finite` is allowed to be
  nonempty. I replayed `isolated_iff`, `orbit_limits` and
  `outside_finite` in `CrossingsReview`, and `anchor_limits` in
  `Resolution`. The latter shows that the admissible crop anchors
  are cofinite in every infinite closed orbit and have the same
  accumulation set as all infinite seeds.
  [Limit proofs](../../TDCSG/Walls/CutDescentLimits.lean) ·
  [Crossings review](referee-report-crossings.md) ·
  [Anchor check](../../scripts/continuation/Resolution.lean)
- **Penrose transport and price.** The transport hypothesis fixes
  one anchor before the crop size and one word per direction after
  the scale. The two norm tests constrain both endpoints of the
  entire lens. `critical_zero_crop_obstruction` confirms that an
  infinite orbit at $R$ can fail this test.
  `some_threshold_anchor_requires_contact` uses the necklace seed
  to verify an actual witness above $R$ whose anchor requires a
  rim contact at the attained entrance price. The lower price
  bound uses the irrational three-direction walk
  `infinite_orbit_of_three_lenses`, and the fixed physical disk
  limit is `tendsto_sInf_penroseWindow`. Combining that limit with
  `isLeast_cyclotomicWindow_all` gives `eventual_penrose_iff_all`.
  On a physical disk of radius $\rho>0$, eventual feasibility of
  the ten directions holds exactly for $r\ge T(c)+\rho$ at every
  centre, including $T(c)=R$. At equality every scale works.
  `zero_width_cyclotomic` checks the degeneracy at disk radius zero
  even with nonzero scale.
  [Three-direction proof](../../TDCSG/Walls/PenroseWindowLower.lean) ·
  [Price limit](../../TDCSG/Walls/PenroseWindowCost.lean) ·
  [Transport guide](walls-penrose-transport.md)
- **Affine lenses.** `exists_midpoint_centerWalk` keeps a single
  walk across the family of windows. `exists_word_of_common_centerWalk`
  gives its single spelling. The small-mismatch construction
  preserves the whole affine map by composing the two descents with
  a near-zero word and inverting the target descent.
  `word_on_criticalLens_iff` extends this to general mismatch and
  gives the exact aligned-ball criterion. `large_mismatch_tangent`
  tests a represented translation of arbitrarily large displacement
  with a boundary-touching starting point at half the displacement,
  and shows that each smaller lens is empty.
  `aligned_left_turn` checks a nonidentity rotation between aligned
  critical seeds on the entire source disk.
  [Lens guide](walls-midpoint-lens.md) ·
  [Affine criterion](../../TDCSG/Walls/MidpointLensGlobal.lean)

A useful next comparison is the minimum radius for an actual finite
set of directed Penrose edges versus the price of the entire lens
in the same direction and at the same scale. The results here
leave open the vertex-only crop test at criticality, existence of
an isolated infinite seed above $R$, and universal attainment for
aligned represented affine motions at $R$. The lens constructions
give existence of words without a length bound.

## Replay

Use the built public aggregate for
[`scripts/reviews/LensReview.lean`](../../scripts/reviews/LensReview.lean). Its
named controls and the replayed scripts use only `propext`,
`Classical.choice` and `Quot.sound`.

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Walls.CutDescentLimits \
  TDCSG.Walls.PenroseWindowLower TDCSG.Walls.PenroseWindowCost \
  TDCSG.Walls.PenroseWindowTransport TDCSG.Walls.MidpointLensWalk \
  TDCSG.Walls.MidpointLensWord TDCSG.Walls.MidpointLensAffine \
  TDCSG.Walls.MidpointLens TDCSG.Walls.MidpointLensGlobal
for test in LensReview CrossingsReview PenroseWindow MidpointLens Resolution
do
  lake env lean -j2 scripts/*/"$test.lean"
done
```
