# Referee report on fivefold rows and occupation mixtures

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The three proof chains hold with their stated hypotheses. The
[independent controls](../../scripts/reviews/ArcRowsReview.lean) extend mixture
recovery through erasure and give a negative answer to the unrestricted
finite-crop question in [arc tomography](walls-arc-tomography.md).

## Which observations suffice

1. [OrbitRow](walls-orbit-row.md) uses actual closed fivefold orbits at
   radii above the first critical radius $R$. In `recover`, a common site
   aligns the two charts. Otherwise they are disjoint. The larger-radius
   side supplies the mismatches with bounded gaps. With internal scale
   and axes fixed, `orbit_eq_iff` identifies radius and orbit up to the
   allowed chart choice and translation. It leaves the seed ambiguous.
   In `hidden_radius`, erasing exactly the excess of a nested row defeats
   recovery even though the common occupied sites have bounded gaps.
2. `ArcTomography.exists_mask_limit` fixes a nonempty finite mask for a
   chosen radius. The displacement and approach sequences can depend on
   the mixture and test location. Absolute summability leaves countably
   many active circles and justifies the limit. Identical radius-offset
   pairs contribute only their total, as `repeated_row` illustrates.
   [MaskSpectrum.cancel](walls-mask-spectrum.md) discharges the
   cancellation hypothesis for counting measure. Individual chart
   recovery requires distinct translated **sets**.
3. `dense_survivors` applies paired rounding to each open physical ball.
   Its qualifying internal sites have bounded gaps after every translation.
   Thus outside a common erasure with arbitrarily large holes, each
   aligned group still has dense physical probes. `uniform_survivors`
   applies `MaskSpectrum.uniform_slice` to these probes. Given an absolute
   mass bound, a target accuracy and $t>R$, one tolerance controls every
   coefficient at radius at least $t$, uniformly in the erasure. In
   `exact_survivors`, take the target radius itself as cutoff. Other
   radii may approach $R$.

## Finite measurements

`blind_crop` fixes the zero seed, chart zero and **any** target radius
$s>R$. For any bounded internal crop, finite physical probes and
$\eta>0$, some $s<q<s+\eta$ gives an identical crop and identical
probe values. The chart difference has bounded gaps. Weights $+1,-1$
therefore hide a unit target coefficient at total absolute mass two.

`MaskSpectrum.finite_tests` instead assumes access to convolution
values. In `small_mask`, finite alternating sequences with unit peak
make every two-centre convolution value arbitrarily small without a
common mass bound. This obstruction concerns the mask $\{0,1\}$. A useful
next test is a finite occupation menu for mixtures from a compact
parameter family with a prescribed separation from the target.
Recovery at $R$ remains outside these arguments.

## Verification

I inspected the ten source modules added between `b8c8152` and
`ab1478b`, rebuilt their targets and re-elaborated each with fresh
output before consulting the reports. The new controls import
`TDCSG`. All 96 axiom checks across the four scripts used only
`propext`, `Classical.choice` and `Quot.sound`. To reproduce in a
checkout with the public library already built, run

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG.Walls.OrbitRow TDCSG.Walls.ArcTomographyFinite TDCSG.Walls.MaskSpectrum
caffeinate -i lake env lean scripts/reviews/ArcRowsReview.lean
caffeinate -i lake env lean scripts/walls/OrbitRow.lean
caffeinate -i lake env lean scripts/walls/ArcTomography.lean
caffeinate -i lake env lean scripts/walls/MaskSpectrum.lean
```
