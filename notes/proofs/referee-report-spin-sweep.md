# Independent review of symmetric spin sections and sigmoid sweeps

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Reviewed tracks 6 and 8 at `ab1478b` against `b8c8152`. The two main
theorems passed a fresh build and downstream checks through `import TDCSG`.
All printed axiom dependencies were `propext`, `Classical.choice` and
`Quot.sound`. The [independent controls](../../scripts/reviews/SpinSweepReview.lean)
and the original [spin](../../scripts/physics/SpinSymmetric.lean) and
[sweep](../../scripts/smoothing/SigmoidSweep.lean) scripts passed.

## Spin

`SpinSection.splits_iff_of_position_eq_top` classifies multiplicative sections
for full symmetric position groups on at least two sites. The generators
are signed complete cycles with fixed-site phase one and active phase
whose full lap is minus one. The localized lift argument uses conjugation
to preserve phase one at fixed sites. A spare fifth site allows transfer
of a residual fixed-site phase to a moving input. The proof treats degree
two with the total-phase obstruction, and a proper even cycle on three
or four sites is already a transposition. [Source](../../TDCSG/Physics/SpinSymmetric.lean) ·
[Proof guide](physics-spin-symmetric.md)

`SpinSweepReview.three_site_even_turns` checks two overlapping half-turns
on three sites. Their position group is full, they split despite having
only even-length turns, and a row of signs over the identity is attained
exactly when its product is one. The section theorem uses these available
masks but leaves general phase fibres and geometric realization of the
chosen register open. The next test is the exact diagonal subgroup for
the two overlapping four-cycles, before and after reversing the second
cycle at fixed active phase. That tests which phase distinctions remain
available at a fixed position action, as needed for lift-cost comparisons.

## Sigmoid sweeps

`SigmoidSweep.coeff_eq_zero` and `SigmoidSweep.antipodal_coeff` follow the
complex identity after clearing denominators. The comparison uses two
vertical lines and separates decay by absolute speed, then projection
magnitude. Equal radii must have equal signed speeds. The public
`denseRange_forwardWord_logistic_of_irrationalAccess` takes a finite
distinct configuration, a continuous left profile injective on positive
radii, and the squared-radius logistic right profile with nonzero
multiplier and width and positive order. It requires finite-word
irrational access from **every point of the plane**. In the proof, coordinate
freedom preserves earlier free coordinates and keeps a distinct witness
until the product is filled. [Source](../../TDCSG/Smoothing/SigmoidSweepDensity.lean) ·
[Proof guide](smoothing-sigmoid-sweep.md)

- `SpinSweepReview.double_antipodes_local_relation` checks both directions
  of the local identity criterion for `(i, −i, 2, −2)`, with speeds
  `(−1, −1, 1, 1)`, negative cut, multiplier and width. Only the centered
  pair contributes, and its coefficients determine the constant.
- `SpinSweepReview.right_only_center_fibre` starts with the pair `(0, 1)`
  and uses an exact irrational right turn to free the coordinate initially
  at zero. The forward closure contains a collision although every
  finite word keeps the two coordinates distinct.
- `SpinSweepReview.center_obstructs_irrational_access` gives injective
  continuous profiles with nonzero logistic parameters for which zero
  is a common fixed point. It checks failure of access and scalar density.

The [smoothing guide](../smoothing.md) states global access, and the
`right_circle_of_sweep` docstring states its equal-radius speed hypothesis.
The small-turn access argument for logistic and cubic-logistic profiles
uses a written determinant estimate. A next Lean test is to prove access
for a class of widths by formalizing the two-polygon squared-distance
average and applying it in the joint-density theorem.
[Written access proof](smoothing-tuples.md#irrational-access-for-squared-radius-logistic-turns)

## Replay

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
for script in SpinSymmetric SigmoidSweep SpinSweepReview; do
  caffeinate -i lake env lean -j2 -DautoImplicit=false scripts/*/"$script.lean"
done
```

The review replay used an isolated copy of the existing local dependency
objects ahead of the default `LEAN_PATH`. In that copy, direct
`lean -j2 -DautoImplicit=false -o` rebuilt the three `SpinSymmetric`
modules, `SigmoidPolesPair`, the four `SigmoidSweep` modules, the public
aggregates `TDCSG.Physics` and `TDCSG.Smoothing`, the checked-in
`TDCSG.Walls` aggregate and `TDCSG`. All three scripts ran against that
rebuilt root.
