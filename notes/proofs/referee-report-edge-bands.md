# Referee report on the one-loss thresholds and drift bands

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The hard-clock bounds and smooth-clock classification agree with the
Lean statements and the opening synthesis. The hard-clock theorems cover
every substitution budget through cutoff ten. The real-drift
classification covers every positive nominal length at budget three,
while the listed cut tests characterize the two intact word sets
through length forty.

## Hard clocks

`DeletedPulse.Identifies K t L` has a positive nominal length
and quantifies over distinct orders from three through $K$, admissible
widths, independent phases and independent deletion indices. Each
candidate must be within $t$ substitutions of the same received
word of length $L-1$. The pairwise obstruction uses distance at most
$2t$. The membership bit reads the closed right disk along a strict
radius-two left orbit. An omitted reading leaves its turn
in the orbit. [Model and placement](../../TDCSG/Walls/DeletedPulse.lean)

The upper proof of `clean_all_iff` covers the endpoint exception.
When a triple of equal-direction switches survives within $2n$ ticks
it excludes any larger order. When the third switch is lost at the
endpoint, the shorter survivor has two bracketed runs of width
$\lfloor n/3\rfloor$. The other pulse would have to shorten both runs
with one deletion. Orders three through five use an intact
eleven-tick block against orders nine and above. The matching lower
bound uses adjacent orders and can delete different ticks on them.
Fresh examples separated cutoff 60 at 159 nominal ticks but retained
ambiguity at 158. They also checked that the endpoint exception actually
occurs at order eight, width and phase two, with deletion index 22
and survivor length 22. [Clean theorem](../../TDCSG/Walls/ThreeEdges.lean)

For cutoffs nine and ten the finite table checks the new maximum order
against all smaller ones and uses the preceding cutoff theorem for the
rest. The tail proof minimizes four suffix costs over seven normalized
horizons, validates the eight-tick extension on all canonical phases,
and lifts it by induction to arbitrary budgets in the stated tail.
Modulo reduction covers arbitrary phases. The new orders separate
at $8t+11$ surviving bits, one fewer than the full cutoff needs.
Fresh checks gave lengths 48 and 62 at $(K,t)=(9,4)$ and $(10,6)$,
then 53 and 69 at $(9,5)$ and $(10,7)$. At $(10,25)$, 213
separated and 212 did not. The raw order-ten distance lower bound also
held with a loss index outside the compared prefix, as its stronger
statement allows. [Finite table](../../TDCSG/Walls/ThreeEdgesTable.lean),
[tail proof](../../TDCSG/Walls/ThreeEdgesTail.lean)

At cutoff eleven the length $8t+13$ fails at $t=7$. The order, width,
phase and original loss tuples $(10,3,2,68)$ and $(11,3,5,38)$ give
13 mismatches among 68 survivors after 69 scheduled ticks. This is
within the pair allowance of 14. The check is a Lean obstruction
using `DeletedPulse.obstruction` and a kernel computation of
the distance. It leaves the onset of a persistent law at cutoff
eleven open.

```lean
import TDCSG.Walls.ThreeEdgesTail

open TDCSG.Walls.DeletedPulse
open TDCSG.Walls.EdgeCrossover (AdmissibleWidth)

example : ¬ Identifies 11 7 69 := by
  apply obstruction (M := 69) (n := 10) (m := 11) (u := 3) (v := 3)
    (a := 2) (b := 5) (d := 68) (e := 38)
  all_goals first | decide +kernel | (unfold AdmissibleWidth; decide)
```

## Smooth clocks and the comparison

`DriftBands.classification` uses the calibrated logistic orders three
and six, gate width $9/25$, and phase periods four and eight in tick
units. It allows each candidate its own real starting phase and
deleted tick. The proof transports a whole word by checking lower
versus upper phase bounds. Two closed ends permit equality and a
singleton phase. For the ten separating bands it transports a collision
at $N-1$ together with separation at $N$, then uses truncation for
all positive lengths. Fresh Lean checks at $-24/875$ and $24/725$
gave thresholds 38 and 37, respectively. The drifts $1/50$ and
$24/925$ both give 39. Their intact word sets agree through length
37 and differ at length 38, where the latter admits long-clock
hits at both ticks 0 and 37. A separate check exercised transport
at substitution budget 12 within one cut class.
[Band theorem](../../TDCSG/Smoothing/DriftBands.lean),
[phase transfer](../../TDCSG/Smoothing/DriftBandsTransfer.lean)

`OpeningChecks.eight_iff` compares decision predicates for every
positive nominal length at budget three. The hard threshold is 38.
Agreement at 37 and 38 forces the same smooth threshold, whose level
set is $(-8/225,-24/875]$. `OpeningChecks.nine` gives the uniform
difference at length 40. The hard cutoff-nine threshold is 42 and all
smooth thresholds are at most 40. The period comparison in the prose
uses matched initial angles and a known index permutation, while these
decision tests use independent phases. [Downstream theorems](../../scripts/continuation/OpeningSynthesis.lean),
[opening comparison](opening-synthesis.md)

The forty-tick comparison list misses a short-clock event at
length 42. `Matches` holds for $\delta=2/25$ and
$\varepsilon=9/100$ at this length. Only $\delta$ admits
simultaneous hits at ticks 0 and 41. The new weak cut is $88/1025$, where that two-hit test
is still true. This example checks in Lean using the public
`pair_iff` and `SameWords` definitions. It gives a concrete next
test for an arbitrary-length cut list.

An additional exact rational replay found **13 distinct pairs of
survivor sets at nominal length 40**, even after all possible single
deletions are allowed in each gate separately. This is equality of
sets of possible 39-bit words, with no substitutions. At each of
the 25 drift endpoints and gap midpoints of the intact-word
partition, I enumerated the phase cells using `DetunedLoss.phases`
and `row`, formed all 40 single deletions and compared the sorted
sets of bit strings. An independent rational sweep of every phase
endpoint and interval midpoint agreed. The three cuts invisible
to the budget-three threshold change the relevant survivor sets by
36, 50 and 110 words in symmetric difference, respectively across
$-88/975$, $24/925$ and $88/925$. The intact-word theorem extends
equality within each class to its deleted words. Distinctness
between classes is supported by the exact executable comparison
at representatives. This review covers the enumeration. The
[general survivor theorem](smoothing-drift-survivors.md) is a separate
Lean result.
[Phase enumeration and coverage](../../TDCSG/Smoothing/DetunedLossGrid.lean)

## Verification and routing

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Walls.ThreeEdgesTail TDCSG.Smoothing.DriftBands
lake env lean scripts/walls/ThreeEdges.lean
lake env lean --run scripts/smoothing/DriftBands.lean
lake env lean scripts/continuation/OpeningSynthesis.lean
```

These commands passed, along with direct source checks of
`ThreeEdgesBasic`, `ThreeEdges`, `ThreeEdgesTail`,
`DriftBandsTransfer`, `DriftBandsCuts`, `DriftBandsWords` and
`DriftBands`. The build reused the coordinator's separate
`ThreeEdgesTailCheck` rebuild. All 20 public drift-band theorems,
the tested hard-clock theorems including `pulse_tailCertificate`,
and both opening clock comparisons depend only on `propext`,
`Classical.choice` and `Quot.sound`. The exact smoothing replay
checked both adjacent lengths for all 25 drift samples and printed
both last-collision index lists. The two supplemental tests are
available in [the survivor replay](../../scripts/smoothing/DriftSurvivors.lean).

The specialist roles and the research brief give the checked budgets
and domain limits. The three-edge result begins at $K=6$.
Smaller orders use separate checks. The next hard-clock test is
to find the first persistent budget at cutoff eleven. For the
smooth clocks, test which additional cuts persist at longer windows.
