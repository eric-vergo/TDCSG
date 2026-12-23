# One lost reading at two detuned speeds

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Theorem (Lean).** With three substitutions per candidate and one
unlocated loss, the calibrated logistic flags of orders three and six
first separate at **37 nominal ticks** for drift $-8/225$ and **34**
for $8/175$. Count the lost tick in the duration. The additional
surviving readings needed compared with the intact experiment depend
on the drift.

| Drift | [Intact](smoothing-drift-window.md) | Nominal with loss | Surviving | Extra surviving |
| --- | ---: | ---: | ---: | ---: |
| $-8/225$ | 30 | 37 | 36 | 6 |
| $0$ | 31 | 37 | 36 | 5 |
| $8/175$ | 29 | 34 | 33 | 4 |

## What is observed

Use [the common logistic calibration](smoothing-slow-resonance.md)
at arc width $w=9/25$, speed factor $3(1+\delta/8)/4$ and turning radius
$2\cos(\pi w)$. Each candidate chooses its own real starting phase $x$
in tick units. At original tick $i$ the closed opposite-disk flag is

$$
\left[\left\{\frac{x+i(1+\delta/8)}p\right\}\le w\right],
\qquad p=4,8
$$

respectively, with braces denoting fractional part. Each candidate
loses one of $L>0$ readings. All turns still occur. At surviving
position $j$, a loss at $d$ selects original tick $j+[j\ge d]$.
The two loss positions are independent. A common record exists exactly
when the aligned flags disagree at most six times, since those
disagreements can be split between the two substitution budgets.

## Finite certificate

Write $1+\delta/8=a/(25b)$ with $a,b$ natural and $b>0$. For $|\delta|\le1$,
[`separates_iff`](../../TDCSG/Smoothing/DetunedLoss.lean)
decides separation at every positive length and every substitution budget.
In units of $1/(50b)$ ticks the flag at integer phase $u$ becomes

$$
[(u+2ia)\bmod(50pb)\le18pb].
$$

Every edge is even in these units. Keep each edge and the next
half-step of the original grid. This samples every intervening open
cell, including across the phase origin. A coincident rise and fall
can give two hits at the edge and just one on either side. For example,
at negative drift the long clock hits both ticks 0 and 27 at phase zero.

[`cover` and `realize`](../../TDCSG/Smoothing/DetunedLossGrid.lean)
justify a shorter list for the kernel. Start at zero. Each bit can
change from the preceding half-step only at a rise or one half-step
past a fall. Test those phases for every original tick. For each
phase pair, [`scan_iff`](../../TDCSG/Walls/DeletedPulseTest.lean)
checks all pairs of losses by tracking which have already occurred
at the start of each suffix. It evaluates the accumulated phase at
each original tick, including on the two sides of a loss.

The last collisions have the following zero-based labels.

| Drift | $L$ | Phases in ticks | Lost ticks | Disagreements on survivors |
| --- | ---: | --- | --- | --- |
| $-8/225$ | 36 | $904/450,2705/450$ | 7, 2 | 11, 14, 19, 22, 27, 30 |
| $8/175$ | 33 | $848/350,2401/350$ | 14, 10 | 6, 18, 21, 24, 26, 29 |

To shorten a collision, move each later loss to the final nominal
tick. This proves the cutoffs for all $L>0$ in `negative_iff` and
`positive_iff`. The [resonant theorem](transport-synthesis.md#what-one-lost-tick-costs)
gives `zero_iff`. The separate full sweep below finds minimum intact
distance eight at each last collision length. A shared deletion could
remove at most one disagreement there.

## Comparison and replay

At the same budget the [hard radius-two bank](walls-deleted-pulse.md)
of orders three through eight first separates at 38. The script proves
that the smooth pair separates while the hard bank still fails exactly
at lengths 34 through 37 for positive drift and only at 37 for negative
drift. A next test is to
locate the drift intervals around each sample where the deleted cutoff
persists. The rational test treats one rate at a time.

```sh
LEAN_NUM_THREADS=2 lake build TDCSG.Smoothing TDCSG.Walls.DeletedPulseSharp
LEAN_NUM_THREADS=2 lake env lean --run scripts/smoothing/DetunedLoss.lean
```

[The replay](../../scripts/smoothing/DetunedLoss.lean) checks every edge and open
cell at the last collision and the first sufficient length, including
the zero control. The axiom checks report only `propext`,
`Classical.choice` and `Quot.sound`.

For related problems see Berstel and Vuillon on
[coding rotations by intervals](https://arxiv.org/abs/math/0106217)
and Gabrys, Guruswami, Ribeiro and Wu on
[deletions with substitutions](https://arxiv.org/abs/2112.09971).
The proof here uses the closed gate and the specific two orders.
