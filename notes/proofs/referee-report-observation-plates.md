# Independent review of the two observation figures and research roles

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Pass.** I replayed both [figures](../figures/physics/README.md#paired-loss-and-registered-period)
byte for byte, rendered them with `rsvg-convert` and checked the SVG
addresses, supports, angular positions and displayed bits against the data.

## Where the rank drops

I reconstructed the [depth-93 rows](../../TDCSG/Physics/LossCirculationData.lean)
with the frozen depth-67 ports. For the erased word `0000111101001011110000`,
form each column from the corresponding receiver basis vectors, using zero
for a route with a different loss. Reverse only the minus receiver string
in the second packing. Rational elimination without route amplitudes gave
these ranks for the sum and difference.

| Domain | Rows with this loss per route | Ordinary | Reversed |
| --- | ---: | ---: | ---: |
| Full crop | 18 | 34, 34 | 17, 17 |
| Pruned core | 10 | 18, 18 | 9, 9 |

The same two rows share this loss on both routes. After reversal each
one-sided reflected pair gives one direction and the shared pair gives
one more. Removing fibres below ten leaves successively 223, 47 and
27 rows. This is where the [rank bound](../../TDCSG/Physics/PairedLoss.lean)
of nine applies. The converse uses injective route splits, nonzero
amplitudes and a complete decoder. On the twenty sites of the
[figure](../figures/physics/paired-loss.svg), I independently counted
0, 16 and 0 failed scalar Gram entries for the ordinary pairs, the
same pairs after reversal and the nine reversed columns. The crop,
ranks and Gram counts are finite computations.

## What changes at the next tick

At matched phase zero the [circle](../figures/physics/registered-period.svg)
has 64 hits including both endpoints. I checked the two tick orders
and reproduced the shared string at independent phases. The mismatches
at survivors 6, 18, 21, 24, 26 and 29 gain index 32 on the next tick.
Through public Lean imports I derived the universal lower bound of seven
mismatches at 34 scheduled ticks from
[`RegisteredPeriod.positive`](../../TDCSG/Smoothing/RegisteredPeriod.lean)
and `common_record_iff`. I also checked the witness counts, the matched
permutation and the two signed rank bounds. Axiom checks across these
tests and the [generator](../../scripts/plates/ObservationPlate.lean) used at
most `propext`, `Classical.choice` and `Quot.sound`.

## Assignment test and replay

I parsed all eleven [role files](../../.codex/agents/) by name with
`tomllib` and checked their routing against the [guide](../planning/research-agents.md).
Using the documented fallback, I loaded `tdcsg_holography` and followed
its recovery assignment through the [27-row model](../../TDCSG/Physics/PairedLossExamples.lean).
A fresh Lean test checked the two pruning bounds, the swap and the fixed
control. I checked the axioms of `card_le_nine`, `exact_nine` and
`exact_ten_without_swap`. This tests file-based discovery and handoff.
I did not launch another agent or exercise a graphical role selector.

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Physics.LossCirculationData TDCSG.Physics.PairedLoss \
  TDCSG.Physics.PairedLossExamples TDCSG.Smoothing.RegisteredPeriod
lake env lean --run scripts/plates/ObservationPlate.lean --check
```
