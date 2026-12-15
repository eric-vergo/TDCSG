# A moving resonance in two logistic disk records

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Observe one turning circle about zero with the closed unit disk about one.
At orders three and six the sharp length for correcting $t$ substitutions
is $8t+7$ at a certain common logistic width. An arbitrarily small increase
in width can make that length fail. On growing windows the minimum
disagreement fraction follows an explicit curve with a flat initial segment.

![Minimum disagreement against drift and the lost seventh disagreement](../figures/smoothing/slow-resonance.svg)

## The calibrated pair

Fix $1/3<w<1/2$, radius $r=2\cos(\pi w)$, and write
$$
 c=\tfrac34(1+d/8),\qquad
 h=(r^2-1)/\log((1-c)/c),\qquad |d|\le1.
$$
Both candidates use the squared-radius logistic turn with width $h$
and disk radius one. At radius $r$ the turn of order $n$ is $c/n$.
A phase $a$ starts at angle $a-w/2$ in revolutions. The [Lean
calibration](../../TDCSG/Smoothing/SlowResonanceLogistic.lean) proves
$0<r<1$, $h>0$ and the following closed flags at tick $i$ for phases
$x/4,y/8$, which may be chosen independently.
$$
 \left\{\frac{x+i(1+d/8)}4\right\}\le w,\qquad
 \left\{\frac{y+i(1+d/8)}8\right\}\le w.
$$
Braces mean fractional part. All comparisons use the same tick indices.

## A uniform moving-window estimate

Let $M$ be the minimum Hamming distance over the phases on $8N$ ticks.
Put $W=8w$, $D=N|d|$, the total absolute drift in tick spacings. For
$d\ne0$ define
$$
 F(W,D)=\lfloor W\rfloor D+\lfloor D\rfloor\{W\}
       +\max(0,\{D\}+\{W\}-1).
$$
The [window theorems](../../TDCSG/Smoothing/SlowResonanceWindow.lean)
give
$$
 M=N\lfloor W\rfloor \quad(d=0),\qquad
 \left|M-\frac{F(W,D)}{|d|}\right|\le 8(D+1) \quad(d\ne0).
$$
Lean gives a lower bound for every pair and a common
rise meeting the upper bound. The minimum exists since the possible
distances form a nonempty finite set.

The key [pairing](../../TDCSG/Smoothing/SlowResonanceBlocks.lean)
freezes the drift at the start of each block. Opposite ticks four apart
have the same short flag and at most one long hit. Each long hit costs
a disagreement. With common rises every short hit belongs to a pair
with one long hit, giving equality. [Counting the two moving edges](../../TDCSG/Smoothing/SlowResonanceGrid.lean)
by floors gives an error that telescopes over the blocks, including
closed endpoints. The [integrated grid count](../../TDCSG/Smoothing/SlowResonanceRamp.lean)
is smallest when the sweep starts as the extra hit leaves. Each complete
unit of drift then contributes $W$ and each remaining partial unit
can avoid the extra hit for $1-\{W\}$.

**Written limit.** For $N>0$ the error in the fraction is at most
$|d|+1/N$. Hence along $N\to\infty$, $d\to0$ the fraction tracks
$F(W,D)/(8D)$, extended at zero by $\lfloor W\rfloor/8$.
Appending up to seven ticks changes the minimum count by at most seven.
At $w=9/25$ the curve equals $1/4$ through $D=3/25$, returns to
$9/25$ at each positive integer, dips after each such return, and
tends to $9/25$ as $D\to\infty$. Indeed the difference between
$F(W,D)$ and $WD$ is bounded by one. A fixed nonzero detuning leaves a
nonvanishing term in this estimate. The formula concerns the specified
pair. Other order pairs can constrain a larger decoding experiment.

## One tick can decide the order

Two substitution balls of radius $t$ intersect exactly when the distance
is at most $2t$. The [discrimination theorems](../../TDCSG/Smoothing/SlowResonance.lean)
apply this criterion to the actual logistic flags. `ambiguity_bounds`
compares $2t$ with the moving estimate above. At $w=9/25$, $d=0$,
`ambiguity_iff` proves ambiguity exactly for $L<8t+7$.
The lower distance follows by deleting one tick from $8(t+1)$.
The witness realizes the [four/eight obstruction](walls-edge-crossover.md)
with short hits $2,3,6,7$ and long hits $2,3$ modulo eight.
Thus the [hard cutoff](walls-pulse-cutoff.md) suffices at resonance.

**Negative drift.** For every $e>0$ with $(8t+6)e<1/10$ take
$$
 d=-8e,\qquad x=2+(8t+11/2)e,\qquad y=699/100.
$$
The short phase depends on both the budget and detuning.
`detuned_collision` proves ambiguity at $L=8t+7$. Only the final
short hit at tick $8t+6$ disappears. To see strict clearance, the
short offset $x-ie$ stays strictly between $2$ and $2.1$ through
tick $8t+5$ and ends at $2-e/2$. Its fractional offset avoids both
$0$ and the short fall at $0.44$. The long offset lies in
$(6.89,6.99]$, avoiding $0$ and $0.88$ modulo one. This clearance
argument is written. The final gap shrinks to zero with $e$.

For $t=3$, $e=1/800$, the six disagreements are
$6,7,14,15,22,23$. A shared word can assign three to each candidate.
The exact phase sweep gives minima $6,7,7$ at $L=31$ for
$d=-1/100,0,1/100$, respectively. The limiting curve alone loses
this directional distinction.

## Which ticks can change?

The [collar bound](smoothing-collar-transport.md) charges a tick when the
arc displacement reaches its radial clearance. `flips_subset` proves the
index inclusion. For the nominal hard turns $1/n$ and $|d|\le1/2$,
`hard_risk` includes every tick $i\ge n$. Consequently
`hard_budget_fails` exhausts the proposed budget for each candidate
even at exact resonance, where `cutoff` proves discrimination.

Use instead the resonant reference $3/(4n)$ at $x=y=9/10$, on 32 ticks.
The [replay](../../scripts/SlowResonance.lean) gives the following indices.
The susceptible sets agree for the two signs.

| Order | Susceptible | Flips at $d=1/16$ | Flips at $d=-1/16$ |
|---|---|---|---|
| 3 | 15, 19, 23, 27, 31 | 15, 19, 23, 27, 31 | none |
| 6 | 10, 15, 18, 23, 26, 31 | 15, 23, 31 | 10, 18, 26 |

Positive drift flips both records together at 15, 23 and 31. The eight
resonant discrepancies become ten. Negative drift adds three, giving
eleven. Counting all susceptible ticks as substitutions misses these
cancellations.

## Evidence and further tests

The finite theorems above build in Lean. The script checks their axioms
and runs exact integer phase sweeps, separating each endpoint from the
open cell following it and grouping simultaneous events. At 192 ticks
and $D=2$ the positive and negative minima are 66 and 64. The script
also checks every clearance inequality with rational arithmetic. For
the printed rows the angles after reduction have magnitude at most
$\pi$, the degree-24 cosine remainder is bounded by $\pi^{26}/26!$,
and the input approximation to $\pi$ errs by less than $10^{-14}$.
Both cosine and radius errors are below $10^{-12}$. With $i\le31$,
$|u-v|<1/10$ for reference and actual speeds, the arc error is below
$10^{-10}$ and its magnitude below 20. The $10^{-7}$ margin covers
the squared distance and both squared thresholds. These error estimates
and the phase sweep are external to the Lean proofs.

For the fixed irrational rotation discrepancy problem see
[Grepstad and Lev](https://arxiv.org/abs/1404.0165). Here the speed
varies between windows, and no irrationality is required. A next test
is the exact positive-drift threshold before the first bend, including
possible missing terminal ticks. Another is the competition with
orders in ratio three at aperture $2/5$.

```sh
lake build TDCSG.Smoothing.SlowResonance
lake env lean --run scripts/SlowResonance.lean --check
```
