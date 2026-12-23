# Exact pulse duration at every cutoff from eight

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6 · Apache 2.0, see [LICENSE](../../LICENSE)

**Result with a finite computation.** Read the right flag before each clockwise
left turn at radius two. On noncentral strict circles avoiding rim hits, allow
an unknown order $3\le n\le K$, phase and admissible width, and at most $t$
substitutions on consecutive, correctly indexed ticks. For every $K\ge8$ and
$t\ge0$ the least length identifying the order is
$$
 T_K(t)=\max\{A_K(2t)+1,\ 8t+7\}.
$$
Here is the [adjacent formula](walls-edge-crossover.md#exact-duration-near-the-crossover)
and the [physical aperture](walls-pulse-duration.md#1-measurement-and-prior-bounds).
The two terms exchange control **three times** at 26, 30 and every even cutoff
from 34, and **once** otherwise, assigning ties to the adjacent term.

[Lean reduction](../../TDCSG/Walls/PulseCutoff.lean) ·
[Paired blocks](../../TDCSG/Walls/PulseCutoffBlocks.lean) ·
[Finite check](../../scripts/walls/PulseCutoff.lean)

## A finite test at each cutoff

For two admissible pulses of distinct orders $3\le n<m\le K$, take
$P=\operatorname{lcm}(n,m)$ and sort the disagreement ticks in one
period. Repeat this list in both the same
order and the same registration, adding $P$ at each wrap. Write $p_i$
for the resulting tick positions, indexed from zero. For substitution
budget $t$ the required number of ticks is
$$
  \max_{\text{pulse pairs}}\ \max_{i}\ (p_{i+2t+1}-p_i).
$$
Take $i$ in one period. It suffices to start the first phase at zero
and vary the second modulo the greatest common divisor of the orders.
[duration_iff](../../TDCSG/Walls/IndexedPulseDuration.lean) proves
the exact length for the discrete model. For $K≥4$,
[extremal](../../TDCSG/Walls/IndexedPulse.lean) starts immediately
after a maximizing disagreement. The final tick is the $(2t+1)$st
disagreement. Removing it allows the two substitution balls to meet.

For **each fixed $K≥8$**, [all_budgets_iff](../../TDCSG/Walls/IndexedPulseFinite.lean)
reduces the proposed closed formula for every budget to checking the
finite maximum above for $0≤t<K^2$. This leaves the cutoff unbounded.
At $K=8$ [eight_iff](../../TDCSG/Walls/IndexedPulseEight.lean) proves all
budgets. With zero-based indexing, these are extremal examples.

| Errors per record | First sufficient length | Disagreement ticks |
| ---: | ---: | --- |
| 0 | 13 | 12 |
| 1 | 20 | 12, 14, 19 |
| 2 | 27 | 4, 6, 19, 21, 26 |
| $t≥3$ | $8t+7$ | 6 and 7 modulo 8 |

If the two hypotheses have free changes on fixed index sets $A,B$
and paid budgets $t,u$, [possible_iff](../../TDCSG/Walls/IndexedPulseMasks.lean)
shows that a common observation exists exactly when at most $t+u$
disagreements lie outside $A\cup B$. At the calibrated order-three and
order-six [logistic resonance](smoothing-slow-resonance.md), for
$d=0$ and $1/3<w<3/8$, one can minimize over one even and one odd residue
modulo eight, counting only unmasked ticks.
[resonant_iff](../../TDCSG/Walls/IndexedPulseResonance.lean) allows
independent starting phases. Free changes at fixed sites and changes
forced by a single drifting phase are different error models.


## Reduction

Put $q=\lfloor\sqrt{4t+1}\rfloor$, $S(q)=\lfloor q^2/4\rfloor$,
$h=\lceil q/2\rceil$, $G(n)=\lceil 2n/3\rceil$. Then
$S(q)\le t<S(q+1)$. Write $L$ for the proposed length.
The larger order of a pair is $m$. By `proposed_mono` we may test each pair
at $K=\max(m,8)$. By `reduction_iff` only adjacent orders and pairs with
$m<96$ remain. This is a Lean equivalence for the actual substitution balls.
In particular `large_nonadjacent` covers **every** budget. For gaps two
and three, `tiled` partitions an even number of long blocks into pairs
with several permitted separations. Using only one shift can lose too many
endpoint ticks. Pairing visible edges instead can miss a whole run.

## Adjacent orders from 39

Set $n=m-1$, $s$ the shorter run of the short word and $Q=\lfloor m/2\rfloor$.
For $q\le Q+1$ the [column argument and attaining placements](walls-edge-crossover.md#adjacent-orders)
apply unchanged. Indeed $G(n)>q$ and
$h+1<\lfloor n/3\rfloor\le s$ for $m\ge39$ (check 39 and 40 directly,
then use $h+1\le m/4+2$ and $s\ge m/3-4/3$). These are the size inequalities
needed for the two column counts, strict majorities in the corrected case,
and disjointness of the witnessing intervals. In particular the one-tick
correction when odd $q$ duplicates a zero at $3\mid m$ remains necessary.

For $q\ge Q+2$, put $b=\lfloor L/m\rfloor\ge q$ by `full_blocks`.
If $b\le n$ and $b\le2s$, the full columns cost at least
$2S(b)\ge(b^2-1)/2\ge(b+1)m/4$. If $2s<b\le n$, the bound
$bs\ge(b+1)m/4$ follows from $s-m/4\ge1$ and $b\ge m/2$.
For longer prefixes split off full common periods. Each has excess over
one quarter at least $n(s-m/4)$, exceeding $m^2/32+m/4+1/2$ for $m\ge39$.
This covers the worst residual deficit by maximizing
$(b+1)m/4-(b^2-1)/2$ on residual blocks with $b\le2s$.
Thus the distance exceeds $2t$. The four/eight term wins here by the
comparison below, and its [witness](../../TDCSG/Walls/EdgeCrossover.lean)
applies whenever it wins.

## Finite computation with an infinite tail

Use $T=\lfloor K^2/8\rfloor+1$. At $t\ge T$, $q>\lfloor K/2\rfloor$
and the four/eight term wins. For nonadjacent orders the clean case
follows from `clean`, since $L>n+G(m)$. For positive budgets use
$D_r(p)=\min(\lfloor r/3\rfloor,p\bmod r,(-p)\bmod r)$.
The script tests two lower bounds, with $b=\lfloor L/m\rfloor$,
$p=jn$ and $j\ge1$.
$$
 \left\lfloor\frac{(L-p)_+}{m}\right\rfloor D_m(p),\qquad
 2\left(j\left\lfloor\frac b{2j}\right\rfloor+
        (b\bmod 2j-j)_+\right)D_n(jm).
$$
These follow from `PulseDuration.shift_bound` and `paired` on disjoint
groups of $2j$ blocks plus the remainder. For $39\le m<96$ the script
checks the range of $b$ for $1\le t<T$ and first tests each $b$ at length
$bm$ against $t\le\min(S(b+1)-1,\lfloor((b+1)m-8)/8\rfloor)$.
It checks any unresolved budgets individually. For $t\ge T$ a shift works
forever if $4D_m(p)\ge m$ and $D_m(p)(8T+8-p-m)>2Tm$, by rounding the
floor down and comparing slopes. All nonadjacent pairs in this range pass.

Below 39 the remaining pairs use the [exact gap formula](walls-pulse-duration.md#6-finite-computation-limits-and-tests).
For each allowed width pair and relative phase modulo $\gcd(n,m)$,
write $p_i$ for the mismatch ticks, $P=\mathrm{lcm}(n,m)$, and
$p_{i+d}=p_i+P$. Check $4d\ge P$ and compare $\max_i(p_{i+2t+1}-p_i)$
with $L$. When needed it suffices to test $T\le t<T+d$ for the entire tail.
Adding $d$ to $t$ adds $2P$ to the maximum and $8d$ to the bound.
The script also checks attainment by an adjacent pair whenever its term
strictly wins for $8\le K<39$.

The packed comparison stores two periods of positions in base $B$, a power
of two greater than $4P$. Remove the complete cycles from $2t+1$ and shift
by the residual number of digits. Subtraction gives the residual gaps in
parallel without borrowing. For a residual bound $0\le M<P$, adding
$B/2-1-M$ in each digit sets its high bit exactly on overflow past $M$.
A direct scalar scan checks both sides of one threshold per cycle.

## Switches

Write $n=K-1$, $a=n-2q$, $r=t-S(q)$, $\eta=q\bmod2$ and
$\delta=\eta[3\mid K]$. For $0\le r<h$ the adjacent term minus $8t+7$ is
$$
 qa+2\eta-6-6r+
 \begin{cases}G(n)-\delta&2r<h,\\ n-h&2r\ge h.\end{cases}
$$
For $a\ge2$ both branches are nonnegative, using the respective lower
bounds $qa+2\eta+G(n)-\delta-3-3h$ and $qa+2\eta+n-7h$.
For $a\le-2$ both are negative, since the first is already negative at zero
and the second is at most $qa+a-6$. This last case covers all $q>\lfloor K/2\rfloor$.

For $K\ge39$ the remaining blocks have $q\ge19$.
At $a=1$ the first branch stays positive and the second goes from
at least $q-8$ to $3q+1+2\eta-7h<0$.
At $a=0,-1$ the second stays negative. The first starts nonnegative
($q\ge20$ when $a=-1$) and ends at most $qa+2\eta+G(n)-3h<0$.
Within each branch the difference decreases by six per step. Odd cutoffs
visit only $a=0$ among these blocks, even cutoffs visit $1,-1$.
The script checks the smaller cutoffs. At 26 the last budgets before
each change are $40,41,42$ and at 30 they are $54,55,56$.
Other pairs can tie the controlling expression.

## Evidence and scope

Run `lake build TDCSG.Walls.IndexedPulse` then
`lake env lean --run scripts/walls/PulseCutoff.lean --check`.
The sweep passed with 2,759 period-pair and budget combinations below $T$
sent to the gap check, 3,037 cycle representatives and 490,463 packed
upper comparisons including tails. Public import tests covered $K=8,26,3000$,
orders 94 and 96 at arbitrary budgets, and the tiled bound at 38 and 40.
For even $K=2j≥8$, [return_iff](../../TDCSG/Walls/IndexedPulseSwitch.lean)
checks when the adjacent expression returns from strictly below the
four/eight expression at $t=⌊j^2/4⌋$. This occurs exactly for $K=26,30$
and even $K≥34$, counting ties for the adjacent expression. The full
switch count, the general adjacent extension and the global sweep
remain outside these Lean proofs.

[Period recovery](https://doi.org/10.4230/LIPIcs.ESA.2020.5) allows general
seeds. [Streaming mismatch periods](https://doi.org/10.4230/LIPIcs.ISAAC.2025.36)
compare a string to a shift. Here the aperture restricts both clean
candidates. For a [smooth replay](smoothing-collar-transport.md) retain
the physical tick labels. [Actual flips](../../TDCSG/Walls/IndexedPulseMasks.lean)
change the mismatch set by the symmetric difference of the two flip sets.
Simultaneous flips cancel. The [signed drift test](smoothing-slow-resonance.md#one-extra-tick-for-a-slowdown)
uses this registration near the three/six resonance. Hidden deletions
require separate synchronization.
