# Independent review of Sturmian turns and the fivefold marker test

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Both checks pass.** I read the five Lean modules through
[SturmianSlope](../../TDCSG/CriticalRadius/SturmianSlope.lean) and
[MarkerHoldout](../../TDCSG/Walls/MarkerHoldout.lean), re-elaborated
each and tested fresh examples through `import TDCSG` before reading
the articles. Axiom checks used only `propext`, `Classical.choice`
and `Quot.sound`.

## What a flip excludes

The [Sturmian argument](critical-sturmian.md) charges each source
before its letter acts. The two walks may start separately.
Separation by $D/2$ on one common context saves $D^2/16$ by the
midpoint identity. I applied `FlipTree.bound` to the real reflections
$-x,2-x$ at depth two, obtaining squared cost at least two. An empty
root at depth zero accepts even a negative budget. I also checked that
slope zero fails `Flippable`, whereas the golden slope at intercept
$-\alpha$ rules out uniform window costs for these reflections.

For two fixed signed words of one order, `word_slope` needs every
intermediate disk test. The affine argument in `rigidity` uses a
common positive exponent and infinite endpoint range. Commutation
alone permits finite ranges. I checked golden field exclusion at one,
membership at 30, and finite range for the fivefold record at intercept
zero replayed at order 12. The field test alone supplies no valid
paths at a prescribed radius. The [realization theorem](transport-synthesis.md#which-slopes-occur)
allows the radius to vary. A return length can hide several global
actions. A useful next test is to group actual return paths by affine
action within each label before applying the two-map criterion.

## Frozen observations

The [holdout](walls-marker-holdout.md) matches the prospective design
in the local research map. It keeps 191 rows at depth 67, stage 17
and the reflected pair $\pm(0,-2,-2,-2)$, then crosses depths
93, 117, 151 with radii 10 and 13, testing caps 1, 6 and each
bank’s least retention budget. I could verify the recorded design
but could not independently date the freeze.

I separately enumerated the physical signed walk by rotating
$x-c$ in both directions, testing its squared norm by integer
comparison and dividing endpoints by $1-\zeta$ before magnification.
All four radius-18 crops agreed. Global counts were 5,815, 12,333,
17,649 and 28,979. For $q=-1+2y$ I enumerated five coefficients of
$y$ with sums 1 through 4. Fourier inversion bounds each absolute
coefficient by $(4+14+2(1+\varphi))/5<5$ since $|q|\le13$
and the internal window gives $|y^\star|\le1+\varphi$.
The four pentagon tests recovered exactly the same 97 and 157 targets.

I rescored with a radius-19 outer crop, comparing occupied port and
colour pairs directly, with the extra ports first. The marked key
counts and error floors agreed in all six crops, as did the status
totals for all 18 comparisons. Missing targets have no row. At the
least budgets retaining every old centre, conflicts fell and unmatched
counts rose in all six crops.
The budgets were $10\to11$, $17\to17$ and $25\to25$.
`matches_of_union` only rules out label gains at fixed budget.
On the sparse control I checked both labels against
`new_label_succ_iff` and excluded both at zero.

At depth 93 and radius 13, filtering the full export recovered the
205 changed rows exactly. The [rendered plate](../figures/walls/marker-holdout.svg)
agrees with the charges. Of 78 conflicts, 42 cleared and 36 persisted.
Two correct negatives gained a positive label at charge $11+0$.
The 1,069 distinct bare words use 1,391 ports, with 22 lost on
each route. These counts are executable evidence on correlated crops.
A test on newly reached annuli could separate the effect of new rows
from changes in old observations.

## Replay

```sh
export LEAN_NUM_THREADS=2
lake build TDCSG.CriticalRadius.SturmianSlope TDCSG.Walls.MarkerHoldout TDCSG
lake env lean scripts/critical-radius/Sturmian.lean
lake env lean scripts/critical-radius/SturmianSlope.lean
lake env lean --run scripts/walls/MarkerHoldout.lean
lake env lean --run scripts/walls/MarkerHoldout.lean --rows 93 13
lake env lean --run scripts/walls/MarkerHoldout.lean --changes 93 13
lake env lean --run scripts/walls/MarkerHoldout.lean --check
```
