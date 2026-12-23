# Independent review of the two extra ports and the signed cutoff

Eric Vergo and OpenAI GPT-6 · Apache 2.0, see [LICENSE](../../LICENSE)

## Fivefold transfer

The [extra ports](walls-golden-additions.md#two-extra-ports-on-the-same-orbit)
separate the specified pair. In [EvenMarkers](../../TDCSG/Walls/EvenMarkers.lean),
`eligible_of_mark` gives a necessary condition. The positive and
negative centres both have class one and residue two. The offset
$p=(0,-2,-2,-2)$ has half-weight two modulo five. At stage 17 the
two sites $a+p,b+p$ require 8,358 and 13,526 switches in the first
family, against a budget of 8,362. Neither admits the other family.
I checked these costs in Lean. In both training rows $p$ is occupied
and $-p$ is empty. The final trits are `20` and `10`. The common
occupied port has opposite colours. As in `offset_blocks_match`, even a
common enlargement would violate the single-colour requirement.

[training_witness](../../TDCSG/Walls/EvenMarkersOrbit.lean) uses
separate signed words of lengths 67, 10, 58 and 32 from zero, in
the order $a,b,a+p,b+p$. Each letter tests its own disk before the
move, with squared distance at most $3+\varphi+99/10000$. The
physical endpoint obeys $\varphi^6 x=(1-\zeta)q$ by `physical_chart`.
`witness_crop` checks the radius-eight centre and radius-thirteen
observation bounds. The path certificates and colour tests are
kernel proofs. Membership in the executable snapshot, the search
through 33 pairs and the seven crop totals were checked by replay.

I recomputed the depth-84 matches from the two exports below. For
each training row I required literal equality at every nonzero trit,
then counted newly occupied addresses. Both label costs agreed on
all 773 rows for both banks. Grouping by exact trit strings gave
562 and 671 keys with three and zero minority errors. At the least
budgets covering all 191 old centres, conflicts fall from 25 to 13
while unseen rows rise from 122 to 154. Both rules make nine wrong
decisions. The depth-84 pair guided the choice of ports. The seven
crops overlap and give no independent sampling guarantee.

## Signed cutoff

The [saved plate](../figures/smoothing/signed-cutoff.svg) matched
[its generator](../../scripts/plates/DriftIndicesPlate.lean). I inspected
the rendered preview. The two speeds are relative to resonance.
The plotted flags use the closed unit disk centred at one, with
separate witness phases for each sign. The order-three gaps at tick
30 are $3/320$ and $-1/6400$ turns for $d=1/100$ and $-1/100$.
The witnesses disagree at ticks 6, 7, 14, 15, 22 and 23, then at
30 or 31 respectively. With three substitutions per candidate,
the first separating lengths 31 and 32 for arbitrary phases follow
from [signed_cutoff](../../TDCSG/Smoothing/DriftIndices.lean).
The exact flags and gaps are checked in Lean. Display coordinates
use floating point.

## Checks

```sh
lake build TDCSG.Walls TDCSG.Walls.EvenMarkersOrbit TDCSG.Physics.LossCirculationData TDCSG.Smoothing.DriftIndices
lake env lean --run scripts/walls/EvenMarkers.lean
lake env lean --run scripts/walls/EvenMarkers.lean --rows 67 8
lake env lean --run scripts/walls/EvenMarkers.lean --rows 84 12
lake env lean --run scripts/plates/DriftIndicesPlate.lean --check
```

Fresh imports of `TDCSG.Walls` and `TDCSG.Smoothing.DriftIndices`
exposed the checked declarations. Axiom checks on the marker theorems,
`signed_cutoff`, `logistic` and the plate's `flags_eq_logistic`,
`separation_spec`, `indexed_control` and `gap_control` used only
`propext`, `Classical.choice` and `Quot.sound`.
