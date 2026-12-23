# Fivefold exit and exceptional crossings

Eric Vergo and OpenAI GPT-6 · Apache 2.0, see [LICENSE](../../LICENSE)

## One turn at the fivefold necklace

![Two pentagons share two vertices. A closed left turn leaves their eight-site strict orbit.](../figures/physics/fivefold-necklace-exit.svg)

At common radius $S=2\sqrt{4-\sqrt5}$, the two pentagons share $q=i\tan(\pi/5)$
and $-q$. The clockwise right turn $B$ sends $q$ to the marked contact $x=B(q)$
on the left rim. The clockwise left turn $A$ sends $x$ to $z=A(x)$ at
price $S$. The drawing computes the vertices in the exact fifth-root basis
and rounds their coordinates for display. The Lean checks identify the
eight displayed sites with the whole strict orbit of $x$.
[Geometric proof](continuation-five.md), [generator](../../scripts/plates/SeparationPlate.lean)

A lower certificate from $x$ is a finite set that contains $x$, excludes
$z$, and is closed under every signed turn costing strictly less than the
bound. At $S$ the eight-site strict orbit itself is a certificate, and
every certificate from $x$ contains it. The strict orbit from $z$ is dense
in the closed union, so reversing the endpoints yields no finite
certificate. For all pairs of price $S$, the sharp uniform budget is eight
sites with either orientation available. At any exact price $r>S$, one
site suffices in at least one orientation.
[Finite-cut definitions](../../TDCSG/Walls/FiniteCutBasic.lean),
[price and budget theorems](../../TDCSG/Walls/FiniteCutUpper.lean)

## Two ties between levels 105 and 22

![The principal reading difference has opposite endpoint signs in each of two disjoint brackets.](../figures/physics/exceptional-crossings.svg)

The principal reading $P_n(r)$ adds $r^j$ over positive integers $j$ coprime
to $n$. Inclusion–exclusion gives the displayed ten-term formula for
$P_{105}-P_{22}$. Its exact signs at $0.88,0.90,0.97,0.98$ are
$+,-,-,+$. By continuity, each of the disjoint open intervals
$(0.88,0.90)$ and $(0.97,0.98)$ contains a tie. The two weights are
algebraic and irrational. The line joins 136 exact rational samples
rounded to the drawing grid. A [separate coefficient proof](../../scripts/reviews/PrimeReadingsReview.lean)
narrows the first bracket to $(0.88,0.89)$ and proves that the two
brackets exhaust all ties in the open unit interval.
[Reading theorems](holonomy-exceptional-reading.md),
[exact formula and signs](../../scripts/continuation/ExceptionalReading.lean)

## Replay

Run from the repository root. The generator checks the finite data and
compares both SVGs byte for byte. Use `--plate` to regenerate them.

```sh
GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake env lean scripts/walls/FiniteCut.lean
GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake env lean scripts/continuation/ExceptionalReading.lean
GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake env lean --run scripts/plates/SeparationPlate.lean --check
```
