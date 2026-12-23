# Independent review of shared clocks, hinge signs and signed detectors

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The results at `a88fce5` and `99a6d50` pass independent review. I inspected
the definitions and proofs, rebuilt the physics library, replayed the source
proofs and ran fresh checks through `import TDCSG.Physics` before reading
the articles. The checked declarations use only `propext`,
`Classical.choice` and `Quot.sound`. The articles and index statements
agree with the checked hypotheses.

## Shared clock and hinge spin

- `SharedClock.signed_step` and `eval_position` identify the six physical
  sites with the finite action for every signed block. Positive left powers
  subtract ticks, positive phase shifts send label `i` to `i - s`, and the
  rightmost block acts first. I tested two negative powers in both orders
  and got different bays. The active main ticks pass the right test already
  at radius 19/10, the exterior main ticks have distance greater than two,
  and the bays inherit their right distances by reflection. The left
  distances are one for main ticks and at least three for bays.
  [Shared-clock geometry](../../TDCSG/Physics/SharedClockGeometry.lean)
- `cost_le` bounds every spelling and `attain` realizes each triple's
  bound. `card_range`, `single_costs` and `shared_cost` prove 120 actions and
  minima 7, 7 and 10. A separate breadth-first search generated the four
  nonidentity steps from the tick shift and the two right transpositions.
  It matched the certificate and checked all 1,536 changed-separation
  requests across the 16 shift sets. The two disjointness tests are
  necessary at every level. On this square `square_iff` proves sufficiency,
  and `multiple_cost` gives 9 or 10 for a compatible pair of opposite
  shifts. The cost counts signed powers and prescribes planar endpoints.
  [Finite certificate](../../TDCSG/Physics/SharedClockTable.lean) ·
  [Shared-clock theorem](../../TDCSG/Physics/SharedClock.lean)
- `HingeSpin.classification` assumes strict clearance, two full active
  cycles and one shared site. Transported full-turn tests generate pairs.
  A full odd cycle gives access to odd masks. For two even cycles, the
  product of first-line phases equals the permutation sign under both
  composition and inversion. Hence the witnesses fixing the whole plane
  realize precisely the even masks. I built a strict (2,2) register at
  radius two with sites 0, −2 and 2. The parked pair is attainable and
  either parked singleton is excluded by parity. At (4,3) the published
  word selects the first parked fibre and reversing its literal block
  list selects the second. The six-site shared clock has two right
  transpositions and uses a different register hypothesis.
  [Hinge theorem](../../TDCSG/Physics/HingeSpinParity.lean) ·
  [Literal example](../../TDCSG/Physics/HingeSpinExample.lean)

## Signed detectors

- `shape` forces colour counts (6,5,5) up to order, and the cyclic relabelling
  preserves the coloured contraction. `factor` gives
  Δ(w) = Δ(1)(abc)⁵(a+b+c)/3 at sixteen entries, with Δ defined as the
  product-table reading minus the cyclic-table reading. In a fresh check
  the mixed triple (1,−2,3) gave −5184 times the all-ones gap. The earlier
  lower bound `blend_sixteen` covers arbitrary rational weights.
  [Colour count](../../TDCSG/Physics/TorsionSignedColour.lean) ·
  [Factorization](../../TDCSG/Physics/TorsionSignedMoment.lean)
- A missing weight makes every wiring tie. A nonzero product and total
  cost sixteen. A nonzero product and zero total cost seventeen.
  `diagonal_eq` cancels the correction from repeating one edge by
  redirecting a cell in a fifteen-factor readout. At distinct endpoints
  it retains the new isolate and its independent cell count. Loops need
  no redirection. `fixed_duplicate` chooses one edge before the weights
  and replica type, and `gap_unit` proves invariance under positive
  replication. I tested cancellation at (1,−3,2), a common repeated
  edge for its cyclic rotation at another replica count, and a loop.
  The cost counts factors with multiplicity, including repeats. Each
  vertex has its own independently summed replica, while factors
  incident at the same vertex share its state. Cells may coincide.
  [Correction](../../TDCSG/Physics/TorsionSignedMerge.lean) ·
  [Exact costs](../../TDCSG/Physics/TorsionSigned.lean)

The square search and the concrete Lean examples test the models. The
universal minima and parity obstruction follow from the named proofs.
The next joint clock test is to track all six fibre phases above the
specified ten-block endpoint action, then compare them with the phases
from unrestricted words on the same square. The detector proof supplies
one fixed edge existentially. Computing its index and the excess at
each edge would give a numerical calibration for that wiring.

## Replay

```sh
export LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file
lake build TDCSG.Physics.SharedClock TDCSG.Physics.HingeSpin TDCSG.Physics.TorsionSigned TDCSG.Physics
lake env lean scripts/physics/SharedClock.lean
lake env lean --run scripts/physics/HingeSpin.lean
lake env lean scripts/physics/TorsionSigned.lean
```
