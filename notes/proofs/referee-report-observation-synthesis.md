# Independent review of ordered observations and recovery

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

I reviewed the [observation synthesis](observation-synthesis.md) against the
library at `55d15fa` and the final plate script. The integrated build and
test passed, including 4,654 orbit engine checks and 16 animations.
Lean's default kernel replayed all 262 library roots from 48 declaring
modules and 12 named script theorems with their dependencies. I decoded
the exported name indices and verified that every requested declaration
was present. Both the
public-import axiom checks and the exports used only `propext`,
`Classical.choice` and `Quot.sound`. The build replayed unused-tactic
warnings in `CriticalRadius/Eight.lean` and `CriticalRadius/Twelve.lean`.

## Checked claims

- [`RegisteredPeriod`](../../TDCSG/Smoothing/RegisteredPeriod.lean) uses a
  closed gate on the calibrated orbit about 0 with the test disk of radius
  one about 1. Coprimality and the gate bounds give the exact flag period at
  every phase. Odd denominator and matched angles give the permutation.
  The [registered checks](../../scripts/smoothing/RegisteredPeriod.lean) cover
  unmatched phases, the even resonant period, and the failure of a common
  planar word at two adjacent registrations. Matching the published
  disagreement sets through 36 survivors uses those two particular loss
  witnesses.
- The [one-loss records](../../TDCSG/Smoothing/DetunedLoss.lean) allow
  separate phases and separate unlocated losses, then three substitutions
  per candidate. The sharp nominal lengths at drift $-8/225,0,8/175$ are
  $37,37,34$, with $36,36,33$ survivors. The hard bank through eight
  [agrees with the resonant smooth pair](../../TDCSG/Smoothing/RegisteredPeriod.lean)
  at all positive lengths exactly for budgets at least four. Independent
  `import TDCSG` checks at positive drift give 64 hits on each matched-zero
  flag and different bits at tick 2. Moving the long phase to $1/350$
  changes its hit count to 63. The positive-drift pair disagrees at
  survivor 6, where the hard four/eight pair agrees.
- The [finite-menu minimum](../../TDCSG/CriticalRadius/SturmianPlacementMenu.lean)
  assumes at least one feasible word pair. One pair attains the optimum
  for every phase. [Strict rephasing](../../TDCSG/CriticalRadius/SturmianStrict.lean)
  gives an infinite orbit at the attained radius with no uniform clearance
  on any tail. The [character bound](../../TDCSG/Continuation/ReadingNorm.lean)
  uses the degree of a nonzero difference at positive levels.
  The [signed torsion factorization](../../TDCSG/Physics/TorsionSigned.lean)
  uses one rational mixture on all factors, arbitrary summed assignments
  and a common nonempty replica set. A zero total with nonzero product
  raises the minimum degree to 17.
- [Pooled motion](../../scripts/smoothing/RegisteredSynthesis.lean) assumes a shared
  correction class and one word preserving every frame per assignment.
  The square's [common swap](../../TDCSG/Physics/SharedClock.lean) costs ten
  signed blocks. Either phase separately costs seven. The
  [spin classification](../../TDCSG/Physics/HingeSpinParity.lean) uses full
  strict cycles whose intersection is one site and words with planar
  identity. Reversing the parked-sign word interchanges the selected
  parked label in the checked $(4,3)$ example.
- [The two-cut bound](../../TDCSG/Physics/JointTailClip.lean) applies to a
  single encoder and arbitrary density targets in unhalved trace norm.
  The Lean $2/3$ qutrit bound uses prescribed basis targets. The strict
  arbitrary-target bound is a [written argument](referee-report-joint-tail.md#stronger-qutrit-test-written-argument).
  The [reflection formula](../../TDCSG/Physics/ReflectionCost.lean) is a
  single-cell optimum.
- The [marker retention theorem](../../TDCSG/Walls/MarkerAnnuli.lean)
  assumes the old keys remain included. The first-arrival and depth-93
  crop numbers use executable enumeration. The
  [reflected recovery converse](../../TDCSG/Physics/PairedLoss.lean)
  needs both amplitudes nonzero, injective loss/receiver splits, the
  reflection on the surviving support and decoder completeness. The
  [27-row control](../../TDCSG/Physics/PairedLossExamples.lean) proves
  the sharp reflected dimension nine in Lean and attains ten when
  both diagonal cells stay fixed.

The [plate replay](../../scripts/plates/ObservationPlate.lean) matched both SVGs
byte for byte. The displayed ten-pair code has 16 failing scalar Gram
entries after reversal. The rank converse excludes every dimension-ten
code under the reflected crop hypotheses. Visual design and independent
orbit reconstruction were covered by separate reviews.

## Replay

```sh
export LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file
d=$(mktemp -d "$PWD/.lake/observation-review.XXXXXXXX")
roots=notes/proofs/observation-roots.txt
lake build TDCSG
lake test
awk 'BEGIN {print "import TDCSG"} {print "#print axioms " $2}' "$roots" > "$d/Roots.lean"
lake env lean "$d/Roots.lean"
lake env leanexport TDCSG -- $(awk '{print $2}' "$roots") > "$d/library.ndjson"
lake env leanchecker --from-export "$d/library.ndjson"

replay_script () {
  file=$1
  shift
  lake env lean -R scripts -o "$d/$file.olean" scripts/*/"$file.lean" || return
  lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec leanexport "$@"' \
    sh "$d" "$file" -- "$@" > "$d/$file.ndjson" || return
  lake env leanchecker --from-export "$d/$file.ndjson"
}
replay_script DetunedLoss positive_gap negative_gap
replay_script SturmianPlacement SturmianPlacementChecks.budget_misses
replay_script SturmianStrict SturmianStrictChecks.five SturmianStrictChecks.mixed
replay_script RegisteredPeriod RegisteredPeriodChecks.unmatched RegisteredPeriodChecks.even \
  RegisteredPeriodChecks.same_changes RegisteredPeriodChecks.doubling
replay_script ObservationPlate ObservationPlate.flags ObservationPlate.witness ObservationPlate.shared
lake env lean --run scripts/plates/ObservationPlate.lean --check
```

The export check follows each `in` index through the `pre` of its
`str` or `num` node to build the qualified name, then checks that every
requested name occurs on a declaration record. The `axiom` records
independently give the axiom set. In the public Lean environment
`getModuleIdxFor?` identifies the declaring module of each root.
Files under `$d` are disposable.

The hard bank's survivor-index comparison gives a test for wider drift
intervals. For each clock, partition the drift line where two rise or fall
phases coincide modulo the clock period, at each cutoff and one tick
earlier. The order of phase boundaries can be tested on each open interval.
At an endpoint the closed gate can add both hits, so check those drift
values directly. This would determine whether the observed gain persists
locally and when a hard-bank disagreement pattern ceases to transfer.
