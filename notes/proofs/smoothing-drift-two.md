# The first forty-tick drift merger takes twenty deletions

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

At forty scheduled ticks, the calibrated order-three and order-six logistic
clocks retain all thirteen drift classes for each deletion budget from zero
through nineteen. At twenty deletions, drifts $-1/10$ and $-88/975$ merge.
The observable is the pair of complete sets of possible survivor words,
one set per labelled clock. The two clocks range independently over all
starting phases and choices of deleted ticks. The receiver knows the
number of scheduled and surviving ticks and reads the surviving bits exactly.
[Recovery proof](../../TDCSG/Smoothing/DriftTwo.lean),
[sharp merger](../../TDCSG/Smoothing/DriftTwoSharp.lean)

## Short tests inside long survivor words

For a drift $\delta$ with $|\delta|\le1/10$, the two gate readings are
$[(x+i(1+\delta/8))/p\bmod1\le9/25]$ with $p=4,8$. These are the flags
of the closed opposite unit disk for the two actual logistic rotations,
with a common radius and width at that drift. `observedAfter_iff` identifies
an $L-r$-bit survivor with an increasing choice of $L-r$ original ticks.
Any scattered subword of length at most $L-r$ in an intact word extends to
an $L-r$-bit survivor by keeping more ticks. Its presence anywhere in a
survivor is therefore a test of the same intact language. This is the
content of `attainable_iff_exists_observedAfter` and `SameAfter.test`.
[Logistic calibration](../../TDCSG/Smoothing/SlowResonanceLogistic.lean),
[survivor definitions](../../TDCSG/Smoothing/DriftTwoBasic.lean)

Nine binary subword tests, each at most 21 bits, distinguish the thirteen
classes. The Lean certificate checks their presence or absence at
thirteen rational representatives using the exact finite phase grid.
The intact partition transfers the result to every real drift in
range, including the cut endpoints. `after_iff` and `twice_deleted_iff`
give the equivalence with `Matches`, and `after_classes` gives exactly
thirteen classes. The tests operate on sets of possible records.
[Phase-grid coverage](../../TDCSG/Smoothing/DetunedLossGrid.lean),
[intact partition](smoothing-drift-bands.md)

## Why twenty deletions suffice for a merger

At both witness drifts, the short clock can produce $(0110)^{10}$.
Partition this word into the twenty adjacent pairs $01,10,01,10,\ldots$.
Choosing one bit from each pair produces every binary word of length
twenty. The long clock has the same intact word set at the two drifts.
The short intact word sets differ, which the comparison at $-88/975$
detects. At nineteen deletions, the 21-bit alternating pattern
$(10)^{10}1$ is attainable on the short clock at $-88/975$ and absent at
$-1/10$. `merger_forty_iff` proves the first merging budget, and
`twenty_deletion_witness` specifies the drifts.
[Mixed-pair proof](../../TDCSG/Smoothing/DriftTwoSharp.lean),
[alternating-word check](../../scripts/smoothing/DriftTwoChecks.lean)

## Other scheduled lengths

`merger_two_short` verifies mergers at five, six and seven ticks, with
drifts $-1/10$ and zero. `not_merger_before_five` rules out an earlier
merger. Equality at a longer schedule implies equality at every shorter
schedule with the same deletion budget by taking survivor prefixes.
This gives `SameAfter.shorten`. It suffices to test at eight ticks and at
new intact cuts to rule out further mergers through forty.
[Short-window and prefix proofs](../../TDCSG/Smoothing/DriftTwoWindows.lean)

At 42 ticks, require hits at survivor positions $0,1,3,4,6,39$ on the
short clock. In $0\le\delta\le1/10$, two hits cannot have original gap
two. The two disjoint observed gaps $1\to3$ and $4\to6$ therefore each
contain a skipped tick. With both losses accounted for, survivor
positions $0,39$ read original ticks $0,41$. Those endpoint hits are
possible exactly for $\delta\le88/1025$. Phase zero and deletion of
original ticks two and six realize the test throughout this closed
interval. `marked_42_iff` proves the cutoff, and `separates_42` gives
drifts $2/25$ and $9/100$ across it. The argument uses `lift_span` for
any increasing choice of ticks and extends the one-loss gap test to
two disjoint gaps.
[Length-42 proof](../../TDCSG/Smoothing/DriftTwoWindows.lean),
[earlier one-loss test](smoothing-drift-survivors.md#beyond-forty),
[edge lift on hard clocks](walls-three-edges.md)

The exact arithmetic census covers lengths 2 through 64. A single
deletion merges previously distinct classes only at length 5. Two
deletions do so at lengths 5, 6 and 7. At lengths 40 and 41 there are
thirteen classes, at 42 fourteen, and at 64 forty-one. Each of these
counts is the same for intact words and for one or two deletions.
An independent integer enumeration agrees on the merger lengths
and the count at 64.
The census uses the written coverage argument below. The Lean
theorems certify the specific windows and tests stated above.
[Exact census](../../scripts/smoothing/DriftTwoSweep.lean),
[earlier enumeration](referee-report-opening-synthesis.md#how-long-does-a-deletion-hide-a-drift-class)

To cover all real drifts in the census, note that the labelled rise and
fall phases can change their circular order only when
$\delta=8(p(k+e)/n-1)$ for $1\le n<L$ and
$e\in\{-9/25,0,9/25\}$. Sort these rates in range, include both drift
endpoints and check each boundary and each interposed midpoint. The
intact word sets stay fixed inside each open cell, and the two
successive deletions are a function of those sets. At the boundaries,
the exact phase grid includes the coincident transitions for the
closed gate. Equality of the number of intact and survivor classes
therefore rules out a merger at that length. The classification for
arbitrarily long windows remains open.

Frid and Jamet study finite words of circle rotations. The saturated
short word here is an instance of the subsequence universality
criterion based on Hébrard's arch factorization. The proof uses the
elementary case of opposite binary pairs.
[Rotation words](https://arxiv.org/abs/1302.3722),
[subsequence universality](https://pmc.ncbi.nlm.nih.gov/articles/PMC7247877/)

## Replay

```sh
export LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file
lake build TDCSG.Smoothing
lake env lean scripts/smoothing/DriftTwoChecks.lean
lake env lean --run scripts/smoothing/DriftTwoSweep.lean 64
```

The downstream examples use the public smoothing import. The checked
theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
