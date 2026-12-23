# Closed rim records after one unlocated deletion

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Let $N=m+1\ge 2$ be the intact length. One letter is deleted and the
survivors are observed up to rotation. Assume every rotation of each intact
record satisfies the rim transition rule. For a separated family $A$ the
bound is
$$
  |A|
  \le
  \left\lfloor\frac{q d^N}{\lfloor N/2\rfloor(4m+b)}\right\rfloor
  + N^2 q^{N-\lfloor N/3\rfloor}.
$$
The parameters $(q,d,b)$ are $(8,7,11)$ at intermediate resolution
and $(18,9,17)$ at fine resolution. The physical hypotheses use
`Closed` and `Separated`. Closure is the transition condition on the
finite calibrated observation cycle. See `closed_intermediate_card_le`
and `closed_fine_card_le` in [RimShiftUpper.lean](../../TDCSG/Smoothing/RimShiftUpper.lean).

Two linear survivors from distinct intact records can agree only if the
original records share a cyclic survivor. Within one record, a linear
agreement has at most three intervals on which both intact index offsets
are constant. One interval has length at least $\lfloor N/3\rfloor$.
Choosing cyclic starts $0,2,\ldots,2(\lfloor N/2\rfloor-1)$ keeps the
two offsets distinct modulo $N$ even after either is adjusted by one.
The agreement thus forces repeated cyclic substrings of length
$\lfloor N/3\rfloor$. See `clash_of_collision_rotate` and
`eq_of_collision_even_rotate` in [RimShiftUpperBasic.lean](../../TDCSG/Smoothing/RimShiftUpperBasic.lean).

For the words without repeated substrings, the selected starts form a
linear one-deletion code. Its disjoint insertion families stay in the
constrained language, where the number of length-$N+1$ chains is at most
$q d^N$. The repository proves the constrained packing step in `packing`
and `chain_bound`. [RimDeletionPacking.lean](../../TDCSG/Smoothing/RimDeletionPacking.lean),
[RimDeletionLanguage.lean](../../TDCSG/Smoothing/RimDeletionLanguage.lean),
[Levenshtein's original deletion-to-insertion argument](https://www.mathnet.ru/eng/dan31411).

For a repeated substring, record its start and a forward separation at most
$N/2$, then rotate the first start to zero. Within the missing prefix, each
entry equals one strictly farther to the right. The suffix therefore
determines the prefix by backward induction. The encoding has at most
$N^2 q^{N-\lfloor N/3\rfloor}$ possibilities. Its ratio to $d^N/N^2$
tends to zero since $q^2<d^3$ at both scales. The resulting upper order is
$d^N/N^2$. See `repeated_card_le` and `exceptional_ratio_tendsto_zero`.
[RimShiftUpperCount.lean](../../TDCSG/Smoothing/RimShiftUpperCount.lean),
[RimShiftUpperAsymptotics.lean](../../TDCSG/Smoothing/RimShiftUpperAsymptotics.lean).

The public checks exercise adjacent starts, even starts, a repeated cyclic
substring, two nonempty calibrated families and the two exceptional ratios.
They print the axiom dependencies of the principal results. The
[matching lower bound](rim-centered.md) uses centered partial sums to
locate the beginning of a damaged record.
[Public checks](../../scripts/smoothing/RimShiftUpper.lean)
