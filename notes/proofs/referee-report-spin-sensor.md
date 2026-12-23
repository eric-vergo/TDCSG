# Independent review of simultaneous spin matching and cyclic sensors

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Both results pass review in their stated models. Even admissible orders at
one fixed radius at least 128 give every finite permutation on a suitable
register and no nontrivial law of the planar group. At level
$31\cdot43\cdot71$ and phase budget 105, three single-divisor acquisitions
generate all characters of order dividing 105. Two cyclic slots suffice
to store those readings.
[Spin matching and signed laps](physics-spin-wrap.md) ·
[Cyclic sensors and packing](holonomy-cyclic-sensor.md)

## Spin matching and seam signs

The `gate_zpow_fst` identity connects each first component to a signed
power of the actual closed-disk permutation. The branch proof in
`correction` uses the middle shift $\eta d$, where $\eta$ is the
common suffix slope. Both inputs satisfy the same strict branch and the
phase cancels under literal inversion. The 31 half turns have slope
$-1$ and the clearance in `even_patch` works at mixed orders.
`finite_matching` needs injective lists in the patch with compatible
displacements. `every_size` chooses its sites in a single correction
class. `distinguish` builds one substitution for a finite set of
free-group paths and includes the reversed edges of inverse steps.
[Correction](../../TDCSG/Physics/SpinWrapCorrection.lean) ·
[Matching](../../TDCSG/Physics/SpinWrapMatching.lean) ·
[Planar action](../../TDCSG/Physics/SpinWrapLaw.lean)

The written cost bound counts the slope and the translation coefficients
of the actually active blocks. Each added translation is a difference
of $P$-th roots, where $P$ is the least common multiple of the orders.
The two-generator free ball through length $k$ has $2\cdot3^k-1$
words. For substitutions of at most $D$ blocks, separating them requires
$2\cdot3^k-1\le P(4kD+1)^P$. The resulting lower bound on $D$ is
exponential in $k$. An upper bound in terms of $k$ remains open here.

On the contact register `cycle_powers` attaches the chosen sign on
entry into coordinate zero, including the final step at a full lap.
The average in `disk` uses the powers before that lap. It counts
position, independent of the spinor, for each table colour.
`density_entry` and `bright` distinguish the spin projector from
a balanced comparison with normalized environment records and matching
system output. The coherent comparison is an apparatus hypothesis.
[Signed cycles](../../TDCSG/Physics/SpinWrapCycle.lean) ·
[Reference identity](../../TDCSG/Physics/SpinWrap.lean)

## Acquisitions and packing

The marked product in `Detector.coe_output` cancels marks by permutation
of the cosets. At the three-prime level, each of the six witnesses has
exact prime order and is supported at one CRT coordinate. A shared
prime factor from two coordinates reaches the transfer index when the
budget permits only one copy. Reversal can remove only a factor of two.
`Triangle.two_acquisitions_fail_characters` finds a missing character
for any fixed pair of modes, divisors and decks. I separately enumerated
the 136 mode and divisor pairs with repetitions and checked all six
witnesses. Across all 88,200 unit inputs the three acquisitions and the
two packed outputs gave the same 11,025 reading classes. The cubic and
septic components of the middle reading are powers of the measured
value. One cyclic slot loses information on the independent cubic
coordinates by `Triangle.one_packed_fails_characters`.
[Triangle obstruction](../../TDCSG/Continuation/CyclicSensorTriangle.lean) ·
[Physical and packed readouts](../../TDCSG/Continuation/CyclicSensorPacking.lean)

At eight every directed full-level reading is trivial. Stride five agrees
with one at every directed divisor. Chords forget reversal.
`mixed_eight_injective` combines a directed sign at four with a chord
reading at eight. The unit gate applies at the original level. In a
fresh client, stride seven passes at three and repeats early at 21, so
the original character row vanishes there. The next geometric test is
to realize the marked comparisons of one acquisition with a common disk
word and measure its block cost.
[Two-power controls](../../TDCSG/Continuation/CyclicSensorTwoPower.lean) ·
[Circle tests](../../TDCSG/Continuation/CyclicSensorGeometry.lean)

## Replay

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG \
  $(rg --files TDCSG -g '*Examples.lean' | sed 's/\.lean$//;s/\//./g')
caffeinate -i lake test
caffeinate -i lake env lean --run scripts/physics/SpinWrap.lean
caffeinate -i lake env lean scripts/continuation/CyclicSensor.lean
```

The library and 23 example modules built in 11,930 jobs with 20 existing
unused-tactic warnings in the eightfold and twelvefold critical-radius
files. All 4,654 self-tests passed. The engine checked 16 animations
with zero errors and zero label gaps below three pixels. Fresh clients
passed through the two direct modules, both topics and the umbrella.
They checked the literal planar action at orders 4 and 10 and radius
130, a three-site transposition, the signed seam
at size three, a full lap on a contact at radius $3/2$, and both
bounds on physical acquisitions. The spin script replayed
23,348 blocks at five sites and 45,920 seam comparisons. The sensor
script rechecked the unit gate and the directed and chord controls and
printed axioms for the physical and packed bounds.
[Spin replay](../../scripts/physics/SpinWrap.lean) ·
[Sensor replay](../../scripts/continuation/CyclicSensor.lean)

For the [empty-environment recipe](referee-report-tetrahedron.md#verification-and-replay),
select defining module names beginning with `TDCSG.Physics.SpinWrap`
or `TDCSG.Continuation.CyclicSensor`. All 174 public roots passed
`#check` and `#print axioms`. Each matched its export name and kind.
The roots comprise 101 theorems, 66 definitions, two inductive types,
three constructors and two recursors. Lean 4.36.0's default kernel
accepted the 408,903,906-byte export from an empty environment. The only
axioms were `propext`, `Classical.choice` and `Quot.sound`.

I checked 559 local links and anchors and parsed all eleven role files.
The portable goal matched byte for byte.
