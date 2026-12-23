# Spin sections for all permutations

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

A family of complete turns on $n\ge2$ sites whose position group is $S_n$
has a multiplicative choice of attained spin lifts exactly when both conditions hold.

1. Some even-length turn has a fixed site.
2. Some turn has odd length or $n$ is odd.

An allowed turn is a single cycle of length $m$ with constant active phase
$z$ satisfying $z^m=-1$. Its fixed sites have phase one. Both directions
of the criterion use the actual signed-word relation `SpinSection.Reach`.
See `splits_iff_of_position_eq_top` and the degree-four specialization
`splits_iff_four`. [Lean theorem](../../TDCSG/Physics/SpinSymmetric.lean)

## How the section is constructed

Conjugating a lift transports the phases at fixed sites. Restrict attention
to the support of the proper even turn and take the subgroup of permutations
admitting lifts with phase one outside that support. Full position
reachability makes this subgroup normal in the symmetric group on the
support. It contains the given cycle. For length greater than two, commute
the cycle with a swap of consecutive labels to get a three-cycle. Its
conjugates give the alternating group. The given even-length cycle is an odd
permutation, so the subgroup is symmetric. For length two the generator is
already the required swap. Global conjugation now gives a lift of any swap
that has phase one outside a relabelled copy of the support.
[Localized lifts](../../TDCSG/Physics/SpinSymmetricLocal.lean) ·
[Permutation group background, Milne §4.2](https://math.libretexts.org/Workbench/Group_Theory_4e_%28Milne%29/04%3A_Groups_Acting_on_Sets/4.02%3A_Permutation_groups)

To clean another fixed site, conjugate by the swap exchanging it with the
known phase-one site. Divide the two lifts to obtain a diagonal row with
the desired correction at that site and phase one at a fifth site. Compare
the diagonal with its pullback by a swap of those two sites. This isolates
the correction and its reciprocal. Move the reciprocal to a site that the
original transposition exchanges. Multiplying these corrections clears all
fixed sites. On three or four sites a proper even turn already exchanges
just two sites, so its conjugates have every fixed phase equal to one.
[Fixed-site normalization](../../TDCSG/Physics/SpinSymmetricLocal.lean)

A full lap of a proper turn, multiplied by its conjugate under a swap
across its support, gives a sign change at two sites. Transport and
multiplication supply all even masks. An odd lap supplies the other
parity. With an odd turn, use a mask on one moving input to make the
total phase of each chosen basepoint swap equal to one. When all turns
have even length and $n$ is odd, negate all but one moving input. This
even mask gives phase minus one at the fixed sites and preserves the
required total minus one. In either case, after dividing out the constant
character $\chi$ the two moving entries are reciprocal. With a common
basepoint, their values define a site function $d$ and the attained
multiplicative formula $\chi(g)d(g i)/d(i)$. Here $\chi$ is trivial when
there is an odd turn and is the permutation sign in the all-even case.
[Sign masks](../../TDCSG/Physics/SpinSymmetricMasks.lean) ·
[Gauge construction](../../TDCSG/Physics/SpinSymmetric.lean)

## Why both conditions are needed

Full positions include an odd permutation, so at least one allowed cycle
has even length. If that cycle and every other even cycle move every
site, $n$ is even. Take $N$ to be $n$ times the product of all positive odd
integers at most $n$. The $N$th power of each local phase reads the
permutation sign, first on the generators and then on every attained row.
On three or more sites a section would assign a transposition phase
with square one at a fixed input, in conflict with the negative reading
at the even exponent $N$. For any even $n$, if all turns have even
length, the existing total-phase obstruction rules out splitting. This
also handles degree two. [Pointwise obstruction](../../TDCSG/Physics/SpinSymmetric.lean) ·
[Total-phase obstruction](../../TDCSG/Physics/SpinSectionSplit.lean)

## Controls and scope

All these examples attain every position.

| Sites | Turns | Outcome |
| --- | --- | --- |
| 4 | $(0123)$ and $(012)$ | No split. The only even turn moves every site. |
| 4 | $(0123)$ and $(01)$ | No split. The degree and both lengths are even. |
| 4 | $(0123)$, $(012)$ and $(01)$ | Splits. |
| 5 | $(0123)$ and $(0124)$ | Splits with no odd turn. The supports overlap in three sites. |
| 6 | $(012345)$ and $(012)$ | No split despite the odd turn. |

The examples use the clockwise half-angle phases. Their full position
groups are proved by short permutation identities and the cycle and
adjacent-swap generation theorem. The replay imports the public root and
checks all five examples and eight library declarations. The axiom
checks report only `propext`, `Classical.choice` and `Quot.sound`.
[Public replay](../../scripts/physics/SpinSymmetric.lean)

The incoming transfer criterion tests phase products and requires complete
fibres for its converse. Fixed-site cleaning constructs section rows
directly in the attained fibres. This transfers the section to any
registered spin action with the specified turns and phase composition law.
The finite examples certify the turn model. A geometric application must
supply the registered disk cycles and verify their active and inactive
sites. The full phase fibres of overlapping turns remain open. A next test
is to determine the diagonal phase subgroup for the two overlapping
four-cycles on five sites and compare it with the sign masks used here.
[Transfer criterion](physics-spin-section.md#transfer-and-its-limit)

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
caffeinate -i lake env lean scripts/physics/SpinSymmetric.lean
```
