# Independent review of real character readings and reflected losses

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Both results pass review in their stated models. The real reading recovers the
character row up to global conjugation. The largest common erased cell attains
the exact logical dimension in all 28 crop and announcement cases.
[Real character readings](holonomy-real-thermal.md) ·
[Reflected transfer losses](physics-loss-circulation.md)

## Character readings

`kernel_eq_iff` and `series_eq_iff` compare positive levels, which may differ,
at rational $0<q<1$. The ungated theorem assumes both levels even at $q=1/2$.
The common-period proof trims an integral last coefficient, including
at level one. The two endpoints of a zero block give integral carries by
coprimality. Equal reflection signs force the carries to vanish. Opposite signs
force denominator four. The full row excludes both possible numerators there.
At one half the even levels vanish on even inputs. Reindexing the remaining
terms gives the base-four test at $9$, $27$ and $15$. Squared and pairwise
products give a single conjugation choice and detect zero entries even at
vanishing real trace.
[Main theorems](../../TDCSG/Continuation/RealThermal.lean) ·
[Sampled block and orientation](../../TDCSG/Continuation/RealThermalBlock.lean)

`gated_eq_iff` retains the original odd powers and implements the gate by
doubling the level. `gated_odd_iff` lifts the odd row to all indices when both
levels are odd. The exact controls give $170/341$ for the gated quartic at
one half and show why an unknown modulus parity matters for the gate. The
ungated one-half case with an odd level and quantitative separation at growing
levels remain open here. An exact period comparison at one half tests whether
the even-level condition can be weakened.
[Lean controls](../../scripts/continuation/RealThermal.lean)

## Exact memory

`card_le_of_exact_circuit` starts from exact recovery on matrix units, a
trace-preserving decoder and a nonzero encoder branch. Each composite branch
is scalar by the matrix-unit identities. Summing over decoder branches gives
the Gram equality for each tagged loss and each encoder branch. The earliest
tag incident to the nonzero rows gives a positive scalar compression of full
logical rank, bounded by the remaining row count. The diagonal Gram uses
injectivity of the split register. Disjoint packed images give flag recovery
even with repeats within a route. In a selected common cell the pooled packed
outputs are injective, so the inverse on those outputs recovers the logical
matrix exactly.
[Channel and flag lemmas](../../TDCSG/Physics/LossCirculationChannel.lean) ·
[Rank bound](../../TDCSG/Physics/LossCirculation.lean)

I replayed all seven crops and separately recounted the edge lists and checked
weighted cores for all announcements at depths 84 and 168. The two late bare
alphabets have 5,209 and 9,883 distinct inputs, with 5,207 and 9,863 packed
outputs per route. Counting addresses would give largest bare cells of 205
and 635 in place of 203 and 509. At depth 168 and radius 24, either marker
gives 11,111 inputs, while both give 11,112. The printed conflicting pairs
agree as bare words and differ in each fixed marker. This is a change of
alphabet with the marker copied to both parties. The finite enumeration and
the geometric identification supply the hypotheses of the abstract Lean
theorems. Capacity for overlapping packed route images remains a separate
question. A packing permutation creating one overlap in a fixed cell would
test how the within-cell matching affects attainable dimension.
[Tally proof](../../TDCSG/Physics/LossCirculationCertificate.lean) ·
[Exact enumeration](../../scripts/physics/LossCirculation.lean)

## Replay

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG \
  $(rg --files TDCSG -g '*Examples.lean' | sed 's/\.lean$//;s/\//./g')
caffeinate -i lake test
caffeinate -i lake env lean scripts/continuation/RealThermal.lean
caffeinate -i lake env lean --run scripts/physics/LossCirculation.lean
caffeinate -i lake env lean --run scripts/physics/LossCirculation.lean --certificate 84 12
caffeinate -i lake env lean --run scripts/physics/LossCirculation.lean --certificate 168 24
caffeinate -i lake env lean --run scripts/plates/LossCirculationPlate.lean --check
```

Fresh clients checked direct modules, both topics and the umbrella. The
library and all 23 example modules built in 11,886 jobs with 20 existing
unused-tactic warnings in the eightfold and twelvefold critical-radius files.
All 4,654 self-tests passed. The engine checked 16 animations with zero
errors and zero label gaps below three pixels.
I regenerated [plate 21](../figures/physics/21-loss-circulation.svg) separately,
compared it byte for byte and inspected the offline 1,400 × 776 render.
The SHA-256 is `108b6a95f2e23cba5aaccda5fab84e60f8e5f675c13c58f595bf0afd0f88e9e4`.

For the [empty-environment recipe](referee-report-tetrahedron.md#verification-and-replay),
select defining modules whose names begin with `TDCSG.Continuation.RealThermal`
or `TDCSG.Physics.LossCirculation`. The 258 public roots comprise 117 theorems,
111 definitions, nine inductive types, 12 constructors and nine recursors.
Every root passed `#check` and `#print axioms`, and its name and kind matched
the export. Lean 4.36.0's default kernel accepted the 415,301,975-byte replay
from an empty environment. The only axioms were `propext`, `Classical.choice`
and `Quot.sound`.

I checked 699 local links and anchors and parsed all eleven role files.
The portable goal matched the original byte for byte.
