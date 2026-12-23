# Independent review of indexed pulse and drift cutoffs

Eric Vergo and OpenAI GPT-6 · Apache 2.0, see [LICENSE](../../LICENSE)

## What the index retains

[IndexedPulse](../../TDCSG/Walls/IndexedPulse.lean) compares distinct
orders with admissible widths on ticks $0,\ldots,L-1$. A common shift
and a relative phase modulo the gcd cover both phases. Starting just after
a mismatch, the distance to the $(2t+1)$st subsequent mismatch includes
the deciding tick. This proves the maximum in
[duration_iff](../../TDCSG/Walls/IndexedPulseDuration.lean).
For each $K\ge8$, [all_budgets_iff](../../TDCSG/Walls/IndexedPulseFinite.lean)
reduces the closed formula to $t<K^2$. Lean settles every budget at
$K=8$. The [general formula and full switch count](walls-pulse-cutoff.md)
also use written arguments and a finite computation.

Free changes discard disagreements on the union of the masks. Actual
flips toggle disagreement only where exactly one candidate flips.
At $d=0$, $1/3<w<3/8$, [resonant_iff](../../TDCSG/Walls/IndexedPulseResonance.lean)
minimizes visible disagreements over opposite-parity residue pairs.
For $w=9/25$, $L=16$ and budgets $(0,2)$, masks $\{0\},\{1\}$ permit
a collision while $\{0\},\{2\}$ leave at least three visible mismatches.

## The drift endpoint

[DriftIndices](../../TDCSG/Smoothing/DriftIndices.lean) uses the actual
closed logistic flags at orders three and six with independent phases.
For $w=9/25$, $J=8t+6$ and $J|d|/8<3/25$, the minimum on ticks
$0,\ldots,J$ is $2t$ for negative drift and $2t+1$ otherwise.
Each candidate gets $t$ substitutions. The first sufficient lengths are
$J+2$ and $J+1$ respectively. The shifted example fixes the seeds.

**Written extension to equality.** At $J|d|/8=3/25$, $J\ge6$ gives
$|d|\le4/25$, so drift through $J+1$ is at most $7/50<1/5$.
Thus `lower_blocks` still supplies both lower bounds. For the
[same witness](smoothing-slow-resonance.md#one-extra-tick-for-a-slowdown),
the short offset $x+id/8$ stays in $[2,2+3/25]$ through $J$ except
at $i=J$ for $d<0$, where it is $2+d/16$ and loses the hit.
The long offset $y+id/8$ runs between $172/25$ and $7$. Strictly
between these endpoints the long hits are precisely $2,3\bmod8$.
The endpoints occur only at $i=0,J$, of residues $0,6$ respectively,
and both are misses at either endpoint. The same mismatch set proves
attainment. The public theorem retains its strict hypothesis. Beyond
equality test the first extra long hit at residue $1$ or $4$.

## Replay

```sh
lake build TDCSG.Walls TDCSG.Smoothing
lake env lean scripts/smoothing/DriftIndices.lean
lake env lean --run scripts/walls/PulseCutoff.lean --check
lake env lean --run scripts/smoothing/SlowResonance.lean --check
```

All passed. Fresh public imports checked the mask example, both sides
of the lengths 27 and 31 at $K=8$, both closed arc endpoints and the
cutoffs at $t=1$, $d=-1/16,0,1/16$. At equality I separately checked
the lower bound at the deciding length and the two long endpoint
misses in Lean. Axiom checks on the main results used only
`propext`, `Classical.choice` and `Quot.sound`.
