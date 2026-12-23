# Independent review of pulse duration and table correlations

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Both results pass in their stated models. The [radius-two duration](walls-pulse-cutoff.md)
uses correctly indexed substitutions. The [table minima](physics-hexagon-tensor.md)
depend on whether sites may repeat.

## Pulse duration

[PulseCutoff](../../TDCSG/Walls/PulseCutoff.lean) proves
`large_nonadjacent` for every budget when $m\ge96$ and $n+2\le m$, and
`reduction_iff` for the actual substitution balls. The [column proof](walls-edge-crossover.md#adjacent-orders)
extends to $m\ge39$. For $q\le\lfloor m/2\rfloor+1$, even at 39 and 40,
$\lceil q/2\rceil+1<\lfloor(m-1)/3\rfloor$ and
$q<\lceil 2(m-1)/3\rceil$. At odd $q$
and $3\mid m$ a duplicated zero can violate the long aperture. For
larger $q$ the full-block estimate covers the residual deficit after one
common period. With ties assigned to adjacent orders, only the blocks
$m-1-2q=1,0,-1$ can switch control above 38. I also checked the branch
endpoints near the crossover for cutoffs 8 through 100,000.

An independent scalar gap scan covered every pair through 38 and adjacent
pairs through 42. It compared 8,556,195 budget and cycle pairs
over 32,975 cycles, including a full tail interval per cycle. Adding the
mismatch count $d$ to the budget adds two periods to the required length,
at most $8d$. The column extension, finite bounds and switches use written
arguments and computation. A formal certificate for the gap maxima would
close the computational part.

## Table correlations

`contraction_eq` and `ladder_eq` count cube and fifth roots even for
noncommutative groups. The stars preserve both normalizations.
[Relation.lift](../../TDCSG/Physics/HexagonTensorLift.lean) and `sharp`
cover the three partitions at prime three. The graph reductions,
prime-five lower bound and injective comparison have written proofs.

I separately enumerated support grids through the candidate minima,
fixing the first partition up to relabelling and excluding repeated
cells in any two colours. For the vertex-by-block matrix $M$, a left
relation $z$ fails to lift precisely when $z^TMv$ is nonzero modulo $p^2$
for some right kernel vector $v$ modulo $p$. Testing both kernel bases
gave only the hexagon and ladder shapes at three and five. At five the
seven-point pair components have imbalance below five. At ten points
a full-support relation on three matchings forces bipartiteness and
lifts by alternating signs. Thus the forest cost is at least sixteen,
so a separating graph of maximum degree three needs at least eighteen edges.
For injective assignments inclusion-exclusion precedes replica counting.
Each separating quotient of the split matching has the same vertex
count, so its contribution has the same sign. The next test is whether
seventeen entries suffice at seven.

## Replay

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG \
  $(rg --files TDCSG -g '*Examples.lean' | sed 's/\.lean$//;s/\//./g')
caffeinate -i lake test
caffeinate -i lake env lean --run scripts/walls/PulseCutoff.lean --check
caffeinate -i lake env lean --run scripts/physics/HexagonTensor.lean --check
```

[PulseCutoff](../../scripts/walls/PulseCutoff.lean) gave identical output with
and without `--check` and rejected an unknown flag. [HexagonTensor](../../scripts/physics/HexagonTensor.lean)
reproduced the six and sixteen obstructions and both colouring sums.

Fresh clients exercised the direct imports, both topics and `TDCSG`,
including orders 94 and 96 at arbitrary budgets and both tests on
the cyclic group of order fifteen. A separate client instantiated the
two star formulas on permutations of three letters. In the [empty-environment replay](referee-report-tetrahedron.md#verification-and-replay)
select the five defining modules whose names start with
`TDCSG.Walls.PulseCutoff` or `TDCSG.Physics.HexagonTensor`.
All 47 public roots passed `#check` and `#print axioms` and matched the
export by kind and name. Lean 4.36.0’s default kernel accepted the
59,037,433-byte export using only `propext`, `Classical.choice` and
`Quot.sound`.

The library and all 23 example modules built in 11,896 jobs. The 20
unused-tactic warnings came from the existing eightfold and twelvefold
critical-radius files. All 4,654 self-tests passed. The engine reported
zero errors and no label gaps below three pixels in 16 animations.
No new module or script contains proof placeholders, native decision
shortcuts or new axioms. All eleven roles parsed. I checked 770 local links, including 52 anchors,
and confirmed that the portable goal matched byte for byte.
