# One term against every admissible line on any planar placement

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Fix $m>0$ copies of the [crossing tensor](crossing-power.md) and place their
$4m$ labelled sites anywhere in the plane. Choose one of the $2^m$ terms in
the fixed expansion after seeing the placement. A single affine line may
then select either permitted partition in each copy, with either side
selected locally. Only choices realized simultaneously by its open half-plane
count. How much target matrix rank can that term guarantee?

Write $r=\lfloor(m-1)/2\rfloor$. The sharp uniform term rank is $4^r$.
The target rank is $4^m$, so the fraction is $4^{-(\lfloor m/2\rfloor+1)}$.
Multiplying by $2^m$ gives **$1/4$ for even $m$ and $1/2$ for odd $m$**.
The [rank theorems](../../TDCSG/Tensor/CutDiscrepancy.lean)
`universal_rank_floor_iff`, `universal_raw_iff` and `universal_recovery_iff`
quantify over all placements before choosing the term. By `exists_sharp_orbit`
the worst case occurs on distinct sites in any prescribed orbit in the closed
disk union at the fivefold necklace radius. There the menu remains exact on
an open neighborhood.

## Why there are at most $2m$ partition words

Every permitted cut selects exactly one site of each of two labelled pairs
in each copy. Its bit records whether the selected labels disagree. If the
menu is empty, the universal lower bound holds vacuously. Otherwise fix a
witness with normal angle $\varphi$ and word $u$. Direct each pair difference
$d$ toward the selected site. Its projection $P_\varphi d$ is strictly
positive, even if the excluded site sits on the line.

Order the $2m$ pair differences by
$s(d)=(\Im d\cos\varphi-\Re d\sin\varphi)/P_\varphi d$. For another
admissible normal angle $\theta$,
$$
P_\theta d/P_\varphi d
=\cos(\theta-\varphi)+s(d)\sin(\theta-\varphi).
$$
The negative readings thus occupy a prefix or a suffix. No reading is zero,
so ties need no special choice of order. Complementing all signs changes
neither pairwise disagreement nor the partition word. Starting at $u$,
flip one bit for each pair in order. Every realized word appears on this
walk, which flips each bit twice and ends at $u$.
[Lean geometry](../../TDCSG/Tensor/CutDiscrepancyGeometry.lean)
proves containment and the bound in `exists_covering_walk` and
`card_realizable_le`. Some intermediate states may have no common threshold.

Conversely, for every prescribed walk there is a [stable placement](switch-synthesis.md)
on any one fivefold necklace orbit realizing its entire range. That
construction changes the placement. The original sites need only
realize a subset of the walk found by sorting their pair differences.

## Balancing the switches

The active bits at a step are the intervals between first and second
switches that contain the step. The two-color result of Antonios Antoniadis,
Falk Hüffner, Pascal Lenzner, Carsten Moldenhauer and Alexander Souza,
[Balanced Interval Coloring, §2.2, Theorem 2](https://doi.org/10.4230/LIPIcs.STACS.2011.531)
(STACS 2011, pp. 531–542), uses consecutive events and a bipartite
constraint graph. The [Lean proof](../../TDCSG/Tensor/CutDiscrepancyWalk.lean)
derives the needed discrete case by a matching argument.

Group consecutive switches in pairs. Any $k$ bits occupy $2k$ distinct
positions, hence touch at least $k$ pairs. By
[Mathlib’s finite Hall theorem](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Combinatorics/Hall/Finite.lean)
each bit can choose a different pair it touches. Each pair is chosen once.
Mark one switch from its assigned bit with $+1$ and the other switch with
$-1$. Each bit and each pair now has both signs. Every prefix has sum
between $-1$ and $1$, since completed pairs cancel.

Choose a word $w$ disagreeing with $u$ exactly where the first switch
is positive. Each switch decreases the Hamming distance to $w$ by its
sign. Thus every distance differs from the initial distance by at most
one (`exists_balanced_word`). Complement $w$ if necessary to make its
initial distance at least $\lceil m/2\rceil$. Every state is now at
distance at least $r$ (`walk_floor`). The [oriented rank identity](cut-synthesis-rank.md)
gives term rank $4^{d_H(w,v)}$ at partition word $v$, proving the bound.
The exact prefix and suffix menu forces some distance at most $r$ for
every term, giving sharpness.

## When a placement improves the bound

By `improvement_iff`, strict improvement is possible exactly when the
closed Hamming balls of radius $r$ about the realized words leave some
term uncovered. For instance, put the two pairs in copy $j$ at
$\pm(2j+1)$ and $\pm(2j+2)$ on the real axis, labelling positive sites
alike, starting at $j=0$. The only possible word is all zeros. The
all-ones term retains the entire target rank. The
[downstream checks](../../scripts/tensor/CutDiscrepancy.lean) prove this for
all $m>0$, verify orbit-restricted sharpness, and test the zero-copy
exception to the cardinality bound. Cuts outside the two crossing
partitions and other tensor decompositions remain outside these estimates.

    env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build +TDCSG.Tensor
    env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DautoImplicit=false -DwarningAsError=true scripts/tensor/CutDiscrepancy.lean
