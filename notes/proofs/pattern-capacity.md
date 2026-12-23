# How much can the common table encode?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**The largest logical dimension correcting every known one-site loss is
$\lfloor m/2\rfloor$ for $m\ge2$.** Every smaller positive dimension
works. The first qubit needs four sites. Every nontrivial code attaining
singleton recovery here has distance exactly two.

The support consists of the $2m$ rows of the [common table](pattern-synthesis.md),
with $B(i,j)=1$ exactly when $j<i\le j+m$. All indices start at zero.
Allow arbitrary complex amplitudes in the $2^m$-dimensional register
of $m$ qubits, zero off those rows. Choose orthonormal logical columns
before the loss. No row, mask or phase label survives separately.
The [decoder](../../TDCSG/Tiling/DistanceRecovery.lean) knows the lost
set and must recover every logical matrix unit.
[`capacity`, `exists_iff`, `trivial_code`, `Supported.distance_eq`](../../TDCSG/Tiling/PatternCapacity.lean)

## Why two classes per independent direction are necessary

Write $P_t=1^t0^{m-t}$ and $Q_t=\overline{P_t}$ for its bitwise
complement. For $0\le t<m$ these are rows $t$ and $t+m$.
At $t=m$ the two roles at zero are exchanged.
Let $x_t,y_t$ be their amplitude rows across logical columns.

Assume logical dimension at least two. The [singleton tests](../../TDCSG/Tiling/PatternCapacityBasic.lean)
give two scalar matrices at each $t$.

1. Subtract the projector for bit $t$ equal to one from the preceding
   such projector. At zero use the last bit equal to zero as predecessor.
   The difference compresses to $x_t^*x_t-y_t^*y_t$.
2. The erased matrix entry with row zero and column one compresses to
   $x_t^*x_{t+1}+y_{t+1}^*y_t$. Only the pairs
   $(P_t,P_{t+1})$ and $(Q_{t+1},Q_t)$ agree on all survivors with
   the required erased bits. Their surviving strings are distinct.

In the first matrix the common diagonal difference must vanish.
If positive, any two distinct entries of $x_t$ have strictly larger
product of squared magnitudes than the corresponding entries of $y_t$,
contradicting equality off the diagonal. The negative case is symmetric.
Equality of the two forms gives $y_t=z_t x_t$ with $|z_t|=1$.

Now multiply the second scalar matrix on the left by $x_t$.
The result is $\|x_t\|^2 x_{t+1}$ plus a multiple of $x_t$.
Thus a nonzero class forces its successor into its line. This includes
the seam by the phase relation. The [Lean proof](../../TDCSG/Tiling/PatternCapacityUpper.lean)
uses the corresponding two-coordinate identity in `Supported.adjacent`.

Each nonzero run contributes at most one direction. More directly,
the first rows $x_t$ span the logical coordinate space by orthonormality
and the phase relation. Choose a basis among them. Each selected class
and its successor form a pair disjoint from every other selected pair,
even if the entire cycle is occupied. Hence twice the dimension is at
most $m$ (`Supported.disjoint`, `Supported.card_le`).

## Attainment and larger losses

For $0\le i<\lfloor m/2\rfloor$ prepare
$$
|i\rangle\longmapsto (|P_{2i}\rangle+|Q_{2i}\rangle)/\sqrt2.
$$
This uses two words per letter and one coherent binary choice.
The complementary-pair construction is the one in
[Smolin, Smith and Wehner, Lemma 1](https://arxiv.org/pdf/quant-ph/0701065#page=2).
The [formal proof](../../TDCSG/Tiling/PatternCapacityLower.lean)
checks normalization, support and recovery directly.

Partition columns into consecutive pairs, adding the extra column to
the final pair at odd length. For $m\ge4$, **a known loss works for this
encoder exactly when it meets at most one block and leaves at least one
site in each block** (`recoverable_iff`). In that case the survivors
identify every word and a nonempty loss sees either constant string
with probability $1/2$. Two blocks reveal a change of bit for some
letter and none for letter zero. A missing block makes consecutive
letters collide on the survivors, switching the mask at the last block.
The corresponding off-diagonal logical entry is $1/2$ (`gram_entry`).
These are the full matrix tests of
[Knill and Laflamme, Theorem 3.2](https://arxiv.org/pdf/quant-ph/9604034#page=13).
For distance, the [sample bound](factor-leak.md) applies through the
periodic realization of the table.

### When does the construction describe all maximizers?

The [normal form](pattern-rigidity.md) answers this at even $m\ge4$.
One can change the parity of the selected classes, choose phases or
apply a unitary change of logical basis. Every optimum still loses
exact recovery with any pair of erasures. At five sites there is
an optimum using three classes, two of them adjacent.

## Controls and scope

Use the integer line in column order, with distance $|j-k|$ and
adjacency at one. The register has diameter $m-1$ in these units.
At five sites the two columns use `00000`, `11111` and `11000`, `00111`.
Among all 32 loss sets the recoverable ones are the empty set,
the five singletons and precisely three pairs.

| Separation | Recoverable pairs | A failing pair |
|---|---|---|
| 1 | $\{2,3\},\{3,4\}$ | $\{0,1\}$ |
| 2 | $\{2,4\}$ | $\{0,2\}$ |

Losing $\{0,1\}$ gives identical outcome probabilities but leaks a
coherence. At $\{1,2\}$ the outcome 00 has probability $1/2$ versus
zero. The [downstream checks](../../scripts/tiling/PatternCapacity.lean)
also show that the four-site columns agree on every word with the
[earlier code](factor-leak.md) after permuting the taps by
$[3,1,2,0]$. At two sites the normalized even and odd parity sums
pass every singleton diagonal test yet fail recovery. An off-diagonal
entry is $1/2$.

[The same ordered support](../../TDCSG/Tiling/PatternSynthesis.lean)
occurs on fivefold returns, in the specified chart-zero seed packets
and on a periodic mechanical word of slope $m/(2m+1)$. Return-time
separations multiply the displayed distances by the sampling stride,
which is two for the periodic control and may differ for golden returns.
Chart addresses need not preserve this metric. The result concerns
direct preparation on these sites. It supplies no gate count, tiling
legality criterion or assertion about discarding unused time registers.
Compare the spatial erasure test in
[Li and Boyle, Appendix A](https://arxiv.org/pdf/2311.13040#page=9).

**Next test for sampling and channel recovery.** Fix a different list
of taps and identify its patterns that agree after one deletion.
Check whether their compressed matrix entries still force a cycle
of dependent neighbors. The row count alone does not give the two
transition identities used here.
