# How many labelled lines recover a summand?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Fix the sites, the two crossing partitions in each copy and their labels.
One unknown word $w$ indexes the summand `term w` in the fixed expansion.
Select $q$ admissible affine lines before learning $w$. Keep their individual
flattening ranks in order. The lines need only give a permitted split in
each copy, with either orientation. Repetition is allowed.

On **every prescribed fivefold necklace orbit** through a seed in the
closed union, two stable placements at width five have the same number
of distinct partition words, ten, and different exact read costs, four
and five. More generally the antipodal prefix and suffix table costs
$m$ reads. Every switch walk admits this budget. For every $k\ge1$ and
$m\ge 2^k+2k-1$ there is a stable placement with $2m$ distinct words
requiring at most $m+1-k$ reads. These are Lean theorems
`matched`, `exact_iff`, `universal` and `logarithmic` in
`TDCSG.Tensor.CrossingPower.CutSynthesis.RankGaps`.

## The exact test

By [the rank identity](../../TDCSG/Tensor/CutSynthesisRank.lean),
a line with row $a$ returns $4^{d(w,a)}$, where $d$ is Hamming
distance. [RankGaps](../../TDCSG/Tensor/RankGaps.lean) proves
`resolves_iff` for actual physical lines. Local reversals disappear.
Xor both candidate terms $u,v$ with the first observed row $a$, and let
$y$ be the coordinatewise difference of the resulting zero-one vectors.
For another row $b$ the distance difference is

$$
d(u,b)-d(v,b)=\sum_j y_j - 2\sum_{j:b_j\ne a_j} y_j .
$$

Every vector in $\{-1,0,1\}^m$ occurs in this way. The terms collide
exactly when the total vanishes and the second sum has zero successive
differences. Its initial value is zero. Thus the wrap difference also
vanishes. Theorems `separates_iff` and `circulation_iff` work for any
table, even with repeated reads. For a stable walk, `physical_iff` in
[RankGapsWalk](../../TDCSG/Tensor/RankGapsWalk.lean) quantifies over
all choices of row indices in arbitrary order.

To see the graph, start at walk time zero, observe that row and then
read in increasing order. Make each gap a vertex. Draw one directed
edge per bit from its first switch's gap to its second switch's gap.
The difference of the changed-column sums across a gap is the signed
outgoing flow less incoming flow. In particular a loop cancels.
`flow_eq` proves this with half-open event intervals and `flow_iff`
gives the exact criterion. A separating list admits no nonzero signed
circulation of total zero. The first reading matters even when every
subsequent difference vanishes.

## Two sharp costs

[RankGapsFive](../../TDCSG/Tensor/RankGapsFive.lean) uses the order
$a,\ell,d,\ell,b,a,c,b,d,c$ starting at zero. At times $0,4,6,8$
the active sets are $\varnothing,ad,bd,cd$. Consequently
$y_a=y_b=y_c=-y_d$ and $y_\ell=2y_d$. The signed bound forces
all five entries to vanish. The integer kernel without the signed
bound would give the wrong answer. All ten rows differ. Every three
reads fail, even on another placement, since five columns cannot have
distinct two-bit patterns after normalization at the first read
(`width_le`, `five_lower`).

For a prefix and suffix table of width $m>1$, omit both the prefix
of length $i$ and its complementary suffix. The two columns around
boundary $i$ now always agree, or always disagree for the wrap
boundary. They coincide after normalization. Thus each of the $m$
boundaries needs a read. The $m$ proper prefixes suffice since the
full-prefix distance follows from the empty-prefix distance.
For a general walk, read at zero and immediately after every first
switch except the last. A nonzero difference of total zero has at
least two nonzero entries. The earliest of their first switches
exposes that entry alone (`after_first`). Reading just before each
first switch fails on consecutive pairs, which return immediately
to their initial state.

## Saving reads and retaining every row

Divide $n$ short intervals into $k$ successive blocks of lengths
$L_i\ge2$. Give each block one additional long interval. This makes
$m=n+k$ bits. Write $A_i=\sum_{j<i}L_j$. Short interval $p$ switches
at $6p$ and $6p+7$. Long interval $i$ switches at $6A_i+2$ and
$6A_{i+1}-1$. The integer times specify order only.
[RankGapsOrder](../../TDCSG/Tensor/RankGapsOrder.lean) compresses
these distinct events to a permutation. Successive short intervals
interlace, and each long interval interlaces its block's first short
interval ([RankGapsBlocks](../../TDCSG/Tensor/RankGapsBlocks.lean)).
A repeated row would give a nonempty proper contiguous segment
containing complete pairs only. Interlacing propagates membership
to all pairs, a contradiction. Hence all $2m$ rows differ.

Read the initial row and at thresholds $6p+4$, one per short interval.
The latter sees exactly $p$ and its long interval. If the long
difference in block $i$ is $x_i$, each of its short differences must
be $-x_i$. The total condition becomes

$$
\sum_i (L_i-1)x_i=0.
$$

Choose $L_i=2^i+1$ and put any extra length in the last block.
Each coefficient exceeds the sum of all earlier ones. The final
nonzero entry would dominate, so none exists.
[RankGapsDesign](../../TDCSG/Tensor/RankGapsDesign.lean) proves
`Blocks.realize` for this dominance condition and `logarithmic`
for the stated widths, using the actual orbit placement theorem
[exists_orbit_walk](../../TDCSG/Tensor/SwitchSynthesis.lean).
The resulting $n+1$ reads include the initial weight.

## Limits and next test

`disjoint_bound` proves $2^h\le m+1$ for any $h$ nonzero signed
flows with pairwise disjoint supports and zero changed-column sums
on all reads. Every subset sum of these flows has a different total.
Otherwise their difference would be a signed collision. Any two
totals differ by at most $m$. This applies to edge-disjoint cycles.
It leaves open the sharp general lower bound when cycles overlap.
The next test is to count orientations with a prescribed divergence
vector in a graph of excess $m-q$. A lower bound exponential in the
excess would bound the saving by a logarithm because at most $m+1$
initial weights are available. Adaptive choice, unlabelled answers
and cuts outside the two-choice menu are separate problems.

For context, [Beardon's hypercube criterion](https://doi.org/10.1016/j.dam.2013.02.012)
uses linear equations to test resolving sets.
[Lu and Ye](https://arxiv.org/abs/2012.00396) relate *double*
resolution to coin weighing. Here absolute distances are available.
[Sivashankar's interval queries](https://www.pacm.princeton.edu/events/coin-weighing-interval-queries)
weigh intervals of coins. Here each coin is active for an interval
of queries in switch order. These comparisons use the abstracts.
The Lean proofs use no outside graph or weighing theorem.

Build `lake build TDCSG.Tensor` and run
`lake env lean -DwarningAsError=true -DautoImplicit=false scripts/tensor/RankGaps.lean`.
The [checks](../../scripts/tensor/RankGaps.lean) include an explicit collision
lost at the fourth physical line, a loop invisible to relative readings,
repeated rows and widths 13 and 32. The principal theorems and the six
checks use only `propext`, `Classical.choice` and `Quot.sound`.
