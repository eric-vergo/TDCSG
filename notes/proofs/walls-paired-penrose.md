# Common words on the Penrose graph

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

## Statements

1. A single Borel map into the natural quadrant is injective on each
   one-sided Penrose vertex set. Each coordinate changes by at most six
   on an edge.
2. A quadrant code using at most $B$ common turns per step induces a
   Penrose code using at most $12B$ per edge. A Penrose code gives a
   quadrant code using at most $10B$ per step.
3. An injective two-site code of a Penrose graph with some finite
   common turn bound exists exactly for $r\ge R$. At equality 288
   letters per edge suffice.

## A common index for all sides

The [index](../../TDCSG/Walls/PairedPenroseIndex.lean) sends $z$ to
$$
  (J(\lfloor3\operatorname{Re}z\rfloor),
   J(\lfloor3\operatorname{Im}z\rfloor)),
  \qquad J(n)=
  \begin{cases}
    2n & n\ge0,\\
    -2n-1 & n<0.
  \end{cases}
$$
This is Borel by measurability of the floor and countability of the integers.

Two different vertices of the same side are at least $1/2$ apart.
Take a tile containing the first vertex. If the second is outside this
tile, apply [separation from a tile](../../TDCSG/Walls/RhombStar.lean).
Otherwise both are corners. The sides have length one and the squared
diagonal lengths are $2\pm2\cos\theta$, where $\theta$ is the angle
between two different fifth-root directions. Since
$|\cos\theta|\le5/6$, the squared lengths are at least $1/3$.
Each half-open square of the index has squared diameter $2/9<1/4$,
so it contains at most one vertex on that side. The map $J$ is injective.

A unit edge changes each floor by at most three. Consecutive integers
have images at distance at most two under $J$, including the crossing
from $-1$ to zero. Thus the two indices each change by at most six.

## Moving both sites

[PairGrid.walk and PairGrid.penrose](../../TDCSG/Walls/PairedPenrose.lean)
travel first along one axis, then the other. A negative step uses the
reverse list of inverse letters. This reverses both site trajectories
even when their active letters differ. Concatenation costs at most
$12B$ letters. At equality, applying this to the
[critical tracks](walls-paired-chord.md) costs at most $12\cdot24=288$
letters with arbitrary fixed starting phases.

Conversely, [PairPenroseBound.grid](../../TDCSG/Walls/PairedChordSample.lean)
restricts to the sampled quadrant and concatenates along its walks of
at most ten Penrose edges. The two-site grid threshold therefore applies
in both directions. Distinct sites in the closed disk union can be required
throughout the construction.
