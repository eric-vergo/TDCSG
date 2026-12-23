# Independent review of marked clocks, one lost tick and signed drift

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The three results passed independent review. The proofs, downstream
checks and replays agree on the boundary cases and the stated scopes.
[Thick clock](physics-thick-clock.md) · [Deleted pulse](walls-deleted-pulse.md) ·
[Drift window](smoothing-drift-window.md)

## Marked clock

On the unit register the right test is closed and a positive left power
subtracts ticks. Each signed power occupies one list block. For
$1\le R<3$ the parked points have left distance at least three.
`escape` uses zero mean on each orbit of every nonzero translation,
including at composite levels. Thus a nonempty proper active set gives
`seven` for any distinct input and output pairs. With an empty or full
set an on-register return preserves directed separation. For exterior
endpoints with changed separation, `five_iff` gives the common parking
criterion, `five_le` rules out four blocks and `short` rules out six
where the criterion fails. The radius-two square at phase $-\pi/4$
attains seven. These are endpoint statements for the planar action.
[Construction](../../TDCSG/Physics/ThickClock.lean) ·
[Lower bounds](../../TDCSG/Physics/ThickClockSharp.lean)

For `singleton_iff` the intended tick's angular inequality is weak
and the nearest other tick's inequality is strict. A fresh client
proved exact cost five for the exterior swap $(1,2)\mapsto(2,1)$ at
$R=1$, $p=4$, phase zero. It also checked that the left quarter turn
moves the parked point at $R=3$, and instantiated `uniform_acquire`
with an index-two detector at $p=4$, $R=2$. Its word is uniform over
the certified open interval around phase zero.
[Phase theorem](../../TDCSG/Physics/ThickClockPhase.lean)

## One lost tick

`scan_iff` tests both endpoint losses, coincident losses and distinct
losses. `test_iff` enumerates canonical phases and every width in
$\lfloor n/3\rfloor\le u\le\lceil n/2\rceil$. The cutoffs identify the
order using $L-1$ survivors from $L$ nominal ticks, with $t$
substitutions allowed per explanation after compaction. Two aligned
candidates have a common received record exactly at distance at most
$2t$. The kernel checks the nominal clean thresholds $11,14,15,18,21$
for cutoffs four through eight and $21,28,35,38$ at cutoff eight for
budgets zero through three. An independent enumeration formed all
compacted words and compared them directly across orders. It confirmed
both sides of each finite threshold.
[Exact test](../../TDCSG/Walls/DeletedPulseTest.lean) ·
[Sharp thresholds](../../TDCSG/Walls/DeletedPulseSharp.lean)

`placement` assumes a calibrated strict orbit and retains the missed
turn. `disk_collision` supplies actual width-two orbits of orders seven
and eight. The two choices of loss give equal compacted records at 20
nominal ticks, while `masked_separation` leaves a mismatch at original
index five. A fresh client verified zero disagreements over 19
survivors and one over the next survivor for these same choices.
The general bounds at cutoff eight are $8t+13$ and $8t+44$ for nominal
length. Replay confirmed attainment of the lower bound for
$4\le t\le20$, and of $3K-\lfloor K/3\rfloor-1$ for clean cutoffs
$9\le K\le16$. The resulting general sharpness claims remain open.
[Placement](../../TDCSG/Walls/DeletedPulse.lean) ·
[Physical control and bounds](../../TDCSG/Walls/DeletedPulseBounds.lean)

## Signed drift

The actual orders three and six give the calibrated four- and
eight-tick signals at aperture $9/25$. The drift $d$ is common and
the two initial phases are independent. Under the sweep and edge
hypotheses in `signed_cutoff`, the first sufficient lengths are
$8t+8$ for $d<0$ and $8t+7$ for $d\ge0$. The proof optimizes the
long phase while the short registration crosses at most one edge. The larger
sweep window includes the earlier endpoint $(8t+6)|d|/8=3/25$.
At $t=3$ both
long edges are closed, so `sharp_three` forces an extra hit at
the new equality. Exact ambiguity witnesses put first sufficiency
at 30 for $d=-8/225$ and 29 for $d=8/175$. I separately enumerated
all boundary phases and intervening midpoints using exact rationals at the
two lengths bracketing each threshold. The minima were six and seven
respectively. The same test confirmed the still-valid lengths at
$d=-1/30$ and $d=1/25$. The all-phase breakdown theorem concerns
budget three. The old phase incurs seven disagreements at
$d=-6/175$ over 31 ticks and $d=12/275$ over 30 ticks, while the
adjusted phases attain six at those same drifts and lengths.
[Window](../../TDCSG/Smoothing/DriftWindow.lean) ·
[Breakdown](../../TDCSG/Smoothing/DriftWindowSharp.lean)

## Experimental check of a word shared across registrations

The deletion test suggests retaining the common registration throughout
an acquisition. For the [four-tick clock](physics-thick-clock.md),
take radius two, phases $-\pi/4$ and $3\pi/4$, and the respective active
masks $\{0,1\}$ and $\{2,3\}$. The second mask is the first translated
by two ticks. For a shift $s$ of the first mask, express the requested
map on the reference register as $a-s\mapsto c-s$ and
$b-s\mapsto d-s$. Thus to swap $(2,3)$ at both phases, with shift set
$T=\{0,2\}$, the reference action must swap both pairs $(0,1)$ and
$(2,3)$.

Use main sites $0,1,2,3$ and label the bays of 0 and 1 by 4 and 5.
The positive left power $L^j$ subtracts $j$ on the main sites and
fixes both bays. The right half-turn $R$ swaps $0\leftrightarrow4$
and $1\leftrightarrow5$. These are the exact transition rules of
`shift`, `park`, `hold`, `idle` and `release`. Each nonidentity
power costs one block. The breadth-first search enumerates 120
permutations and gives respective costs seven, seven and ten for
the single shift 0, the single shift 2, and both shifts. A shortest
common word in chronological order is $L^1 R L^3 R L^1 R L^3 R L^1 R$.

```python
from collections import deque
from itertools import product

identity = tuple(range(6))
moves = [tuple((i - j) % 4 if i < 4 else i for i in identity)
         for j in (1, 2, 3)] + [(4, 5, 2, 3, 0, 1)]
cost = {identity: 0}
queue = deque([identity])
while queue:
    state = queue.popleft()
    for move in moves:
        target = tuple(move[i] for i in state)
        if target not in cost:
            cost[target] = cost[state] + 1
            queue.append(target)

def minimum(a, b, c, d, shifts):
    return min((n for state, n in cost.items() if all(
        state[(a - s) % 4] == (c - s) % 4 and
        state[(b - s) % 4] == (d - s) % 4 for s in shifts)), default=None)

assert len(cost) == 120
word = [moves[i] for i in (0, 3, 2, 3, 0, 3, 2, 3, 0, 3)]
result = identity
for move in word:
    result = tuple(move[i] for i in result)
assert result[:4] == (1, 0, 3, 2)
assert [minimum(2, 3, 3, 2, ts) for ts in ({0}, {2}, {0, 2})] == [7, 7, 10]
for a, b, c, d in product(range(4), repeat=4):
    e, f = (b - a) % 4, (d - c) % 4
    if e and f and e != f:
        for mask in range(1, 16):
            ts = {i for i in range(4) if (mask >> i) & 1}
            clear = not any((s + j) % 4 in ts for s in ts for j in (e, f))
            assert (minimum(a, b, c, d, ts) is not None) == clear
```

This finite experiment covers every nonempty shift set of this one
reference mask and all distinct pairs with changed directed separation
at level four. The next test is to formalize the ten-block lower
bound in Lean before extending the common-word analysis to larger levels.

## Verification

I rebuilt the three module families, their topic imports and `TDCSG`
in a separate Lean 4.36.0 artifact directory. Fresh examples using
only `import TDCSG` compiled. Axiom checks on the public claims
reported only `propext`, `Classical.choice` and `Quot.sound`.

```sh
export LEAN_NUM_THREADS=2
lake build TDCSG.Physics.ThickClockPhase TDCSG.Walls.DeletedPulseBounds \
  TDCSG.Walls.DeletedPulseSharp TDCSG.Smoothing.DriftWindowSharp TDCSG
lake env lean scripts/physics/ThickClock.lean
lake env lean scripts/walls/DeletedPulse.lean
lake env lean --run scripts/walls/DeletedPulse.lean
lake env lean scripts/smoothing/DriftWindow.lean
```
