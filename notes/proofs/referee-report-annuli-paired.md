# Independent review of the fivefold annuli and paired loss

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Pass.** The [nine bands](walls-marker-annuli.md) test negative examples
only. On the separate depth-93 crop, the exact logical dimension is ten
in the ordinary order and nine after reversing just the minus survivor.
The [channel certificates](physics-paired-loss.md) and 27-row examples
are Lean theorems. Applying them to the generated orbit uses executable
finite checks and the written argument below.

## First arrivals

I reran the search in physical coordinates, rotating about each centre
in both directions before converting to the chart. I used the quadratic
norm expanded in the four coefficients, five cyclic traces for the
target and $(\varphi-1)^{18}=4181-2584\varphi$ for the mark.
A wider target search gave the same 312 vertices in the three annuli.
Coverage stayed at 40/87, 66/102 and 92/123 from depth 151 through 361.
I matched all 47 missing targets and every exported field of the 328
observed rows in the first band, including both 22-bit losses.

Direct comparison of port symbols across all nine bands gave 7,130
arrivals, 1,420 in the target class and no positive labels. Both budgets
were 25. The 69 and 71 ports gave respectively 294 and four compatible
opposite-label pairs, with maximum charges 15 and 11. Conflicts fell
from 113 to two and false positives from 157 to zero. Unmatched rows
rose from 4,751 to 5,669. The first bare collision in the inner band
survives full marking. The first one in the middle band splits even
on 69 ports, although both centres retain the same negative label.

[`new_label_of_growth_iff`](../../TDCSG/Walls/MarkerAnnuli.lean)
requires persistent keys and test growth at least the maximum growth
at training centres. `wrong_of_slow_growth` uses sparse subsets of four
strictly reachable sites. The finite data leave eventual arrival of
the 114 missing targets open.

## Two packings of the same input

I checked both injective splits, with nonzero normalized route amplitudes
and decoder completeness imposed alongside
[`CrossCell.Exact`](../../TDCSG/Physics/CrossCell.lean).
At bound ten, successive core sizes are $1069,187,9,0$.
If the dimension exceeded ten, [`supported_core`](../../TDCSG/Physics/PairedLoss.lean)
would support every encoder on the empty third core, contradicting
`card_le_of_supported`. For ordinary packing all 2,138 receiver labels
are distinct. Each uniform pair contributes one row per active lost label on
each route. Thus the four route and loss branches on the code are
isometries with orthogonal ranges scaled by the route amplitude divided
by $\sqrt2$. Their unscaled adjoints decode, with the unused complement
sent to a fixed logical state to complete the decoder.

At bound nine I found $1069,223,47,27,27$ and cells $9,8,8,2$.
On these 27 rows, integer elimination on the unweighted maps for the
nonzero lost string gave ranks
$(18,18)$ for their sum and difference in ordinary order and $(9,9)$
after reversal. Reflection exchanges $\pm(4,6,2,-2)$ in the final cell.
This verifies the data for `card_le_of_core_reflection`. The eight
reflected pairs and one four-row column satisfy
[`exact_of_balanced_rows`](../../TDCSG/Physics/PairedLossRecovery.lean).
Accumulating Gram entries by receiver label gave the following failures.

| Uniform supports | Ordinary | Reversed |
|---|---:|---:|
| Ten lexicographic pairs | 0 | 36 |
| Ten pairs from the [figure](../figures/physics/paired-loss.svg) | 0 | 16 |
| Nine reflected columns | 0 | 0 |

Through `import TDCSG` I checked the empty-core argument and instantiated
[`exact_nine`, `card_le_nine` and `exact_ten_without_swap`](../../TDCSG/Physics/PairedLossExamples.lean)
at amplitudes $3/5,4/5$. The last example fixes **both** diagonal cells.
All 24 public results in the four reviewed modules used only
`propext`, `Classical.choice` and `Quot.sound` under `#print axioms`.
A sharper control would fix only the final pair while preserving the
observed reflection on the nine-row cell.

## Reproduction

```sh
export LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file
lake build TDCSG TDCSG.Physics.LossCirculationData
lake env lean --run scripts/walls/MarkerAnnuli.lean
for arg in --training --ports --targets --prune; do
  lake env lean --run scripts/walls/MarkerAnnuli.lean "$arg"
done
lake env lean --run scripts/walls/MarkerAnnuli.lean --rows 151 181 13 16
lake env lean --run scripts/physics/PairedLoss.lean
lake env lean --run scripts/plates/ObservationPlate.lean --check
```
