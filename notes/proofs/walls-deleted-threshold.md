# Exact duration after one unlocated lost tick

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

At radius two, the minimum nominal length that distinguishes orders
three through eight after one unlocated deletion and at most $t$
substitutions is $21,28,35,38$ for $t=0,1,2,3$ and $8t+13$ for every
$t\ge4$. The observer receives one fewer bit. Each candidate may lose
a different original tick. The width $w$ of an order-$n$ pulse ranges
from $\lfloor n/3\rfloor$ to $\lceil n/2\rceil$.
[DeletedPulse.eight_threshold_iff](../../TDCSG/Walls/DeletedThreshold.lean)

## Extending the survivor record by eight

Keep four suffix costs according to which clocks have already lost a
tick. At surviving index $i$ an already used loss makes that clock read
$i+1$. A pending loss either takes effect now and reads $i+1$ or waits
and reads $i$. The phase remains on the original clock in both cases.
Each transition adds the indicator that the two bits differ. A loss
still pending at the end can take place at the last nominal tick.
The four costs start at zero there. This gives a lower bound on the
distance for every choice of both deletion indices.
[DeletedThresholdBasic.lean](../../TDCSG/Walls/DeletedThresholdBasic.lean)

Write $D_j$ for the vector of four costs for $j$ surviving bits at a
given pair of phases. Form the componentwise minimum $P$ of $D_{44}$,
$D_{52}-2$, $D_{60}-4$ and $D_{68}-6$, using natural-number subtraction.
Lean checks that the component with both losses pending is at least
nine. It also checks that prepending eight survivors to $P$ at the
advanced phases bounds $P+2$ at the initial phases. The check covers
every admissible width and canonical phase pair for each of the 15
ordered choices $3\le n<m\le8$.
[DeletedThresholdCheck.lean](../../TDCSG/Walls/DeletedThresholdCheck.lean)

Prepending preserves componentwise inequalities and commutes with
adding a constant to all four costs. Since $P\le D_{44}$, induction
gives $D_{44+8s}\ge P+2s$ at every phase pair. With $s=t-4$, the initial
cost is therefore at least $2t+1$. A common survivor record would have
distance at most $2t$ between the candidates by sharing up to $t$
substitutions on each side. Truncating a longer survivor record places
any later loss at the final nominal tick of the shorter record.
[DeletedThreshold.lean](../../TDCSG/Walls/DeletedThreshold.lean)

## A sharp pair on strict circles

Use the order-four pulse of width one and phase zero with loss index
four, and the order-eight pulse of width two and phase one with loss
index seven. Both loss indices are zero-based original ticks. On the
surviving record, the pairs disagree exactly at indices $i\ge11$ with
$i\equiv3$ or $6\pmod8$. At nominal length $8t+12$ this gives exactly
$2t$ disagreements, so the two substitution balls meet. The next
surviving bit is a disagreement. Both pulses occur on literal
radius-two strict circular orbits, with the original clockwise turn
still performed at a lost reading. The same pair works for every
$t\ge4$.
[Indexed witness and disk realization](../../TDCSG/Walls/DeletedThreshold.lean)

The proof transfers the four alignment states from the finite one-loss
test to an unbounded record length. In a smooth comparison the mismatch
sets can be compared on the surviving indices, while the two original
loss positions specify the physical replay.
[Cutoffs nine and ten](walls-three-edges.md) have the same persistent
linear law starting at substitution budgets five and seven.
[Finite one-loss test](walls-deleted-pulse.md)

Replay the examples and axiom checks through the public import with
`lake env lean scripts/walls/DeletedThreshold.lean`.
