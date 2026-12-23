# Which spin lifts cost no extra blocks?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

On the [shared square](physics-shared-clock.md), **24 of the 120
positional permutations** have all 32 spin lifts at the shortest
positional length. Write $d(p)$ for the signed block cost and $R$ for
the right half-turn. The exact test is

$$d(p)\ge 8\quad\text{or}\quad d(p)=7\ \text{and}\ d(Rp)=6.$$

Among the 24 permutations at seven, six pass. Of the others, four
have two distinct positional moves lowering the distance and give
24 shortest lifts each. The remaining fourteen give 16 each.
Every lift missed at seven costs eight. See
[all_optimal_iff, seven and census](../../TDCSG/Physics/LiftCostCensus.lean).

## The inactive pair decides which edits work

Read the Lean word from right to left. An extra full turn within a
block negates the four active spins. Pull its two inactive sites back
through the suffix to obtain an edge $ij$ on the six input labels.
The changes from editing this word span the binary columns
$\mathbf1+e_i+e_j$. A mask is attainable exactly when its sum against
each binary coloring $c$ satisfying

$$c_i+c_j=\sum_{k=0}^5 c_k\qquad\text{on every edge}$$

vanishes. Indeed these equations describe the annihilator of the span.
Even colorings are constant on each component. Odd colorings must
give a bipartition with odd parts. Thus one word allows every even
mask iff only constant colorings survive. Compare the ordinary incidence
matrix in [Godsil and Royle, *Cuts and Flows*](https://link.springer.com/chapter/10.1007/978-1-4613-0163-9_14).
The [proof of edited_iff, coloring_iff and full_iff](../../TDCSG/Physics/LiftCostGraph.lean)
derives the complementary columns from the spin action.

For every permutation passing the distance test a **single shortest
word** suffices. [single_word_iff](../../TDCSG/Physics/LiftCostFamilies.lean)
proves this with 24 witnesses. Conversely the 24-lift cases require
more than one word, since a binary affine space has power-of-two size.
There are two such permutations at six and four at seven. In each,
two shortest words give two parity classes of size 16 intersecting
in eight. Their union accounts for every shortest lift.
See [crossing_iff, side_iff, overlap and crossing_optimal](../../TDCSG/Physics/LiftCostOverlap.lean).

For example, prescribe images $(3,5,1)$ of sites $(0,1,2)$. Write $s_i$
for the absolute input sign bit in the [square frames](physics-shared-clock-spin.md).
In multiplication order the two words and tests are

| Word | Seven-block lifts from its full-turn edits |
|---|---|
| $LRL^3RL^3RL$ | $s_2+s_3+s_4=1$ |
| $L^2RLRLRL^2$ | $s_0+s_3+s_4=0$ |

Failing both costs eight. The tests are modulo two.

## Two exact cost spectra

A signed block permits any integer exponent. An individual turn
permits only $+1$ or $-1$. The entries count distinct actions on the
six registered spin fibres.

| Cost | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Blocks | 1 | 10 | 37 | 76 | 164 | 344 | 688 | 1096 | 956 | 328 | 112 | 24 | 4 | 0 | 0 |
| Turns | 1 | 4 | 11 | 30 | 74 | 148 | 318 | 622 | 1000 | 1044 | 438 | 116 | 29 | 4 | 1 |

Flipping just the two bays over the identity costs **12 blocks or
14 turns**. This is the unique farthest action in turns. Over the
shared swap all 32 cost ten blocks, but only 24 cost ten turns.
The other eight need twelve turns.
See [bays, farthest and swap_turns](../../TDCSG/Physics/LiftCostCensus.lean).

The [certificate](../../TDCSG/Physics/LiftCostTable.lean) uses three
positional images and five signs. Parity forces the sixth sign.
At each state the length grows by at most one per allowed move and
some move lowers it unless the state is the identity.
[relative_optimal](../../TDCSG/Physics/LiftCostOptimal.lean) transfers
these distances to the full physical spin fibres for every reference
word. [relative_multiplicity, blocks_spectrum and turns_spectrum](../../TDCSG/Physics/LiftCost.lean)
give the per-permutation counts and totals. The [script](../../scripts/physics/LiftCost.lean)
also replays both searches on all twelve signed labels.

Whether a single shortest word always suffices when the union covers
all lifts on other registers remains open. A test case is a larger
clock with several parked labels, keeping the full active supports
in place of the complementary pairs.

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Physics.LiftCost
lake env lean scripts/physics/LiftCost.lean
```
