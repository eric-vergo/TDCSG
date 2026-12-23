# Independent review of real half readings and reflected loss

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Both results pass. I inspected the Lean definitions, hypotheses and proofs,
built the targets and tested fresh imports before reading the guides.

## Half-weight recovery

[Twelfth.kernel_eq_iff](../../TDCSG/Continuation/Twelfth.lean) and
`series_eq_iff` identify the natural-index row up to one conjugation.
The positive moduli can differ. At one half, both rows must take values
in zero and the twelfth roots. I checked levels 13 and 4, and
`rational_eq_iff` at $3/5$ for levels 17 and 23 without that restriction.

Separating the two integer coordinates uses a common period and
irrationality. Level one and simultaneous zeros at two have separate
proofs. For opposite signs the paired search retains the phases needed
for every later product through 24. The kernel checks `exhaust` and
`obstruction`. For equal signs, `root_eq` needs arbitrarily long prefixes.
A nonzero radical witness recovers every rational digit by `read_eq`.
Otherwise multiplicativity permits one fourth- or sixth-root alphabet
per row. Product traces fix the orientation globally.

I reproduced `Half.replay` and independently enumerated ordered prime
assignments with signed carries, excluding two zeros at two. With or
without the additional joint forward bound, 512 survive through 23 and
none through 24. The [local witness](../../scripts/continuation/Twelfth.lean) reaches
$-4$ at 24. Survival gives neither a character collision nor a lower
bound on samples needed for recovery.

I matched [all six gap rows](holonomy-twelfth-carry.md#precision) using
prime-power unit generators, Chinese remaindering and disjoint rational
intervals for distinct values and the minimum gap. The script uses
positive denominators and exact sign comparisons in $\mathbb Q(\sqrt3)$.
At 256 the 3,936 presentations give 1,681 readings. These minima and
the count 512 are experimental. [Twelfth.prime_gap](../../TDCSG/Continuation/TwelfthGap.lean)
proves the principal difference $1/(2^p-1)$, checked separately at $p=2$.
For precision estimates, test a lower bound using the integer norm after
clearing both periods. Higher-order trace projection remains separate.

## Packed loss

I recomputed bare words directly with `walk`, `rows`, `hardware`, `split`
and `word .bare`. Each route keeps 1,369 of 1,391 ports and is injective
on the 191 distinct inputs. The original images are disjoint. Reversing
the minus survivors pairs every $i$ with $190-i$, including 178 ordered
matches across cells. The cells $\{8,178\}$ and $\{12,182\}$ differ on
both erased words. Within each, coherences survive even though a shared
packed word cannot determine its cell or route by `coherent_copy_iff`.

Outside the [nine-row cell](physics-cross-cell.md#capacity-certificates),
the smaller full erased fibres have sizes 1 through 4 with frequencies
114, 44, 20 and 4. With both route amplitudes nonzero, split injectivity,
decoder completeness and exact recovery on every matrix unit,
`row_eq_zero_of_small_fibre` forces **every code of dimension at least five**
onto that cell, including every optimal hidden reversal code.
`card_le_of_involution` and `exact_nine_reversal` give five there.
`card_le_of_large_cell`, `exact_of_disjoint_cell` and `exact_of_supplied_route`
give nine for original hidden and both supplied orders. These are Lean
bounds and witnesses applied to computational crop hypotheses.

[CrossCellCheck.complete](../../scripts/physics/CrossCellCheck.lean) checks noise
normalization for injective splits and squared amplitudes summing to one.
`Exact` alone does not impose those conditions. `decoded_entry` checks
every output entry for each logical matrix unit in the two-cell control,
including required zeros. I also tested singleton fibres with constant
packing, empty labels and reversal with one zero route amplitude. The
last permits the witness but does not meet the upper-bound hypotheses.
To isolate the effect of shared outputs elsewhere, keep the main cell
fixed and repeat fibre elimination on the remaining support.

## Replay

Axiom checks used only `propext`, `Classical.choice` and `Quot.sound`.

```sh
export LEAN_NUM_THREADS=2
lake build TDCSG.Continuation.TwelfthGap TDCSG.Physics.CrossCellRecovery
lake env lean scripts/continuation/Twelfth.lean
lake env lean scripts/continuation/TwelfthGap.lean
lake env lean --run scripts/physics/CrossCell.lean
lake env lean scripts/physics/CrossCellCheck.lean
```
