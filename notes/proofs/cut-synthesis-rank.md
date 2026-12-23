# One summand across the affine cuts

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Four crossing tensors give a sum of sixteen terms. How much of the target's
matrix rank can a single term retain when the line is chosen after the term?
On the [exact affine menu](../../TDCSG/Tensor/CutSynthesisBasic.lean) the
answer is $4/256=1/64$. Multiplying by sixteen gives the normalized
guarantee $1/4$. The corresponding normalized guarantees are $1$ for the
[prefix masks](separated-masks.md) and $1/16$ for
[independent masks](crossing-power.md). The downstream theorem
[`four`](../../scripts/tensor/CutSynthesisRank.lean) checks this comparison
for an affine placement drawn from any orbit in the closed disk union at
the fivefold necklace radius.

## Which cuts count

Take $m>0$ copies and fix a placement $z$ satisfying `ExactMenu`.
Each `Admissible z` is a direction and threshold whose open half-plane
selects one side of one of the two crossing partitions in every copy.
Write $v$ for the word of partitions and $b$ for the local side reversals.
The realized $v$ are exactly the $2m$ prefixes and suffixes of ones, counting
the two constant words once each. A single line must work for all copies.
The [geometry theorem](../../TDCSG/Tensor/CutSynthesisGeometry.lean)
gives stable placements and strict witnesses.

Flattening a tensor makes a matrix indexed by assignments on the two sides.
Swapping sides transposes it up to relabelling. For a product the
[copy ranks multiply](../../TDCSG/Tensor/CrossingPowerRank.lean), so any
local reversals leave the rank unchanged. Thus on the actual selected sites
the target has rank $4^m$ and the term indexed by $w$ has rank
$4^{d_H(w,v)}$, where $d_H$ counts differing positions.
In the [Lean proof](../../TDCSG/Tensor/CutSynthesisRank.lean),
`reading_compl` and `rank_oriented` justify this step.
`ExactMenu.forall_ranks_iff` transfers tests in both directions between
physical cuts and table rows.

## The worst row

Let $D_k$ be the distance from $w$ to the prefix of length $k$.
Its complement has distance $m-D_k$. Hence a common floor $d$ holds
exactly when every $D_k$ lies in $[d,m-d]$ (`row_floor_iff`).
Already $D_0$ and $D_1$ differ by one, so $2d+1\le m$.
For $0101\ldots$ the [prefix distances](../../TDCSG/Tensor/SeparatedMasksRank.lean)
are $\lfloor m/2\rfloor+(k\bmod 2)$. This gives equality in the integer bound

$$
\max_w\min_i d_H(w,B_i)=\left\lfloor\frac{m-1}{2}\right\rfloor .
$$

This is `maximin_iff`. The same number is the covering radius of the
length-$m$ cyclic windows of $0^m1^m$, by
[`block_cycle`](../../scripts/reviews/PatternReview.lean).
[Chung and Cooper, §1](https://fanchung.ucsd.edu/wp/debruijn.pdf)
study how short a cycle can be for a prescribed covering radius.
Here the cycle is fixed.

The largest rank guaranteed on every cut, divided by $4^m$, is $4^{-(\lfloor m/2\rfloor+1)}$.
The $2^m$ terms of the fixed expansion give the sharp
`Laminar.Recovery` threshold $1/4$ for even $m$ and $1/2$ for odd $m$
(`ExactMenu.raw_iff`, `ExactMenu.recovery_iff`). At $m=1,2$ this
agrees with independent masks. At $m=4$ the alternating term has ranks
$64$ and $4$ on the complementary rows $1000$ and $0111$.

## What the ranks identify

For each bit $j$, choose physical witnesses for prefixes of lengths
$j$ and $j+1$ before seeing $w$. Rank increases exactly when $w_j=0$.
The labelled profile therefore determines the summand
(`ExactMenu.profile_injective`, downstream `bit_readout`).
The two orientations of a strictly witnessing line select
different sites and give identical term ranks (`physical_flip`).
The rank calculation allows arbitrary flags algebraically. It gives no
claim that all flags are geometrically available for a given word.

The bounds concern the fixed expansion and the specified crossing
partitions. The [universal bound](cut-discrepancy.md) covers arbitrary
placements within this menu. Cuts outside it remain a separate question.
The rank test does not implement quantum erasure correction.

    env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build +TDCSG.Tensor
    env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DautoImplicit=false -DwarningAsError=true scripts/tensor/CutSynthesisRank.lean
