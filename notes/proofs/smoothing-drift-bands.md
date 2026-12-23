# Ten sharp drift bands after one lost tick

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Theorem (Lean).** On the calibrated logistic pair of orders three and
six with independent phases, lose one unlocated reading per candidate
and allow three substitutions each. For every real drift $|\delta|\le1/10$
and every positive nominal length $L$,
[`DriftBands.classification`](../../TDCSG/Smoothing/DriftBands.lean)
says that [a common record](smoothing-detuned-loss.md) exists exactly
when $L$ is smaller than the value below. All turns still occur. A
separating record has one fewer surviving bit than its nominal length.

| Drift | First separating nominal length |
| --- | ---: |
| $[-1/10,-24/275]$ | 30 |
| $(-24/275,-24/475]$ | 33 |
| $(-24/475,-8/225]$ | 37 |
| $(-8/225,-24/875]$ | 38 |
| $(-24/875,0)$ | 40 |
| $\{0\}$ | 37 |
| $(0,24/725)$ | 39 |
| $[24/725,8/175)$ | 37 |
| $[8/175,24/325)$ | 34 |
| $[24/325,1/10]$ | 31 |

At $-8/225$ the constant interval extends left. At $8/175$ it extends
right. Neither sample has a two-sided neighborhood with its cutoff.

## Moving a complete word

For $p=4,8$ put $r=1+\delta/8$. At original tick $i$ the logistic
calibration gives a hit when $x+ir$ belongs to
$[pk_i,pk_i+9p/25]$ for an integer $k_i$. A miss lies in
$(pk_i+9p/25,p(k_i+1))$. Hold those integers fixed and subtract $ir$
from both endpoints. A common starting phase exists exactly when
each lower bound is below every upper bound, allowing a tie only
between closed ends. The midpoint of the greatest lower bound and
least upper bound works even if they agree.

For signed gaps $|d|<L$ the comparisons reduce to

$$
25d\delta\le 8(p(25k+9)-25d),\qquad
25d\delta<8(25pk-25d),\qquad k\in\mathbb Z.
$$

Reversing the gap and negating a weak comparison handles two misses.
[`words_iff`](../../TDCSG/Smoothing/DriftBandsTransfer.lean)
transfers every word when the comparisons agree. For both clocks
together `lost_iff` keeps each candidate's original loss index and the
same received record at any substitution budget. For the table one
only needs the comparisons through the proposed cutoff $N$. Transfer
[separation at $N$ and a collision at $N-1$](../../TDCSG/Smoothing/DriftBandsSamples.lean)
from a single rational sample, then shorten collisions using
`DetunedLoss.lost.mono`.

## What the cutoff forgets

Through forty ticks [`full_iff`](../../TDCSG/Smoothing/DriftBandsWords.lean)
gives a converse. Two drifts in the table have identical sets of words
for each clock exactly when they agree on
[`Matches`](../../TDCSG/Smoothing/DriftBandsCuts.lean). Use only rows
whose final tick is less than $L$. Tick labels start at zero.

| Clock | Original ticks | What their attainable patterns detect |
| --- | --- | --- |
| Short | $0,1,4$ | The pattern $110$ detects negative drift and $100$ detects positive drift |
| Long | $0,n$ for $n=11,19,27,35$ | Both hit iff $\delta\le-24/(25n)$ |
| Long | $0,n$ for $n=13,21,29,37$ | Both hit iff $\delta\ge24/(25n)$ |
| Short | $0,37$ | Both hit iff $\delta\le88/925$ |
| Short | $0,39$ | Both hit iff $\delta\ge-88/975$ |

These probes exhaust the possible changes. For a right side $8m$
in the comparisons above, only $80|m|\le25|d|$ can matter. The integer
check leaves the sign test and the ten pairs in the table. Each pair
can hit together exactly when the shorter displacement in turns is
at most $9/25$.

At length 40 the comparisons split the range into **13 classes**.
The extra three cuts $-88/975$, $24/925$ and $88/925$ leave the
separation threshold unchanged. For example, the long words at
$1/50$ and $24/925$ agree through 37 ticks. At length 38 only the
latter allows simultaneous hits at 0 and 37. Both thresholds are 39.
The [one-deletion theorem](smoothing-drift-survivors.md) shows the
same 13 classes can be recovered from the two sets of 39-bit
survivors.

## Replay

```sh
LEAN_NUM_THREADS=2 lake build TDCSG.Smoothing
LEAN_NUM_THREADS=2 lake env lean --run scripts/smoothing/DriftBands.lean
```

[The script](../../scripts/smoothing/DriftBands.lean) checks all event values,
the two range endpoints and each intervening midpoint. It prints
survivor and original tick labels for the last collisions at
$\pm1/50$. The public theorem checks across the five modules use
only `propext`, `Classical.choice` and `Quot.sound`.

For related questions see Frid and Jamet on
[counting binary rotation words](https://arxiv.org/abs/1302.3722)
and Gabrys, Guruswami, Ribeiro and Wu on
[deletion and substitution codes](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2022.8).
The next test is to find a probe list for arbitrary lengths and
determine which new word classes change the decoding threshold.
