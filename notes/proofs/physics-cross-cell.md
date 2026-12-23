# Exact recovery across reflected erased cells

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Reverse all 1,369 survivor coordinates on the minus route of the first
[frozen transfer crop](physics-loss-circulation.md). Keep the plus order
and the same 191 distinct bare input words. Each route is sampled
independently of the input with positive probability. The exact logical
dimensions count arbitrary superpositions.

| Minus survivor order | Pooled packed words | Hidden route | Supplied route |
| --- | ---: | ---: | ---: |
| Original | 382 | 9 | 9 |
| Reversed | 191 | 5 | 9 |

The [byte replay](../../scripts/physics/CrossCell.lean) rebuilds the depth-67,
radius-8 crop from the frozen apparatus. It checks 22 erased and 1,369
surviving addresses on each route, distinct whole words, injectivity
within each route, and the pooled matches under both orders. Numbering
rows from zero, reverse packing matches plus row $i$ with minus row
$190-i$ for every $i$. Of those matches, 178 join distinct common erased
cells. A common erased cell is a class of rows having the same pair of
lost words.

There is also a [sharp approximation formula](physics-reflection-cost.md)
for isometric encoders supported on the nine-row cell. With a fair
hidden route the minimum unhalved trace distance between the joint
environment and reference state and a product with the tracial reference
is zero for five logical dimensions and $1/3$ for six.

## Capacity certificates

On the nine-row cell with indices
$70,73,82,86,95,104,108,117,120$, reflection has four transpositions
and one fixed row. For each outside row, take the smaller of its two
erased-fibre sizes, counting all 191 rows. The maximum of these minima
is four.

For an exact circuit, each composite of an encoder, a loss branch and
a decoder is scalar on the logical space. Summing over the
trace-preserving decoder gives a scalar Gram matrix for the loss branch
on each encoder branch. Its rank is bounded by the size of the erased
fibre because the loss branch vanishes outside that fibre. Above the
fibre size the scalar must vanish, so the compressed branch is zero.
Injectivity of the split record forces the corresponding encoder rows
to vanish. Consequently every code of dimension at least five on
this crop is supported on the nine-row cell. This includes every
optimal code for the hidden reversed route.

On that cell the hidden mixed Gram matrix is the reflection
permutation. Its two eigenspace dimensions are five and four. The
[involution bound](../../TDCSG/Physics/RouteOverlapInvolution.lean)
uses these ranks to rule out an exactly recoverable subspace of dimension
six, including mixed encoder circuits. A normalized symmetric vector
on each two-row orbit and the middle basis vector give a
five-dimensional isometric encoder. Both routes write the same
isometric image on this code. The adjoint on that image, completed by
decoder branches on its complement, gives trace-preserving recovery of
every logical matrix unit.

With the route supplied, the two receiver images have disjoint route
tags. Encoding on the full nine-row cell gives exact recovery. The
original hidden order also has disjoint images and the same
nine-dimensional witness. In both cases the fibre bound restricts any
candidate above nine to that same cell, where its dimension is at most
nine.

The abstract rank and circuit statements are checked by Lean.
`packed_single_eq_branches` links the Kraus family to the packed output
on each physical matrix unit. `row_eq_zero_of_small_fibre` and
`restrict_of_small_fibres` give the support argument.
`card_le_of_involution` and `card_le_of_large_cell` use global split
injectivity and packed injectivity on the distinguished cell only.
`exact_nine_reversal`, `exact_of_supplied_route` and
`exact_of_disjoint_cell` give the attaining circuits. The byte replay
checks the finite hypotheses on the literal crop by computation.
[Bounds](../../TDCSG/Physics/CrossCell.lean) ·
[Recovery](../../TDCSG/Physics/CrossCellRecovery.lean)

## Coherence and copying labels

`coherent_copy_iff` characterizes a coherent copy that preserves each
occupied packed ket. It exists exactly when the desired label is a
function of the packed word. A shared word from different routes
precludes a copy of the route. When those routes write it from different
cells, it also precludes a copy of the cell.

Rows 8 and 178 occupy one cell. Their reflected partners 182 and 12
occupy a different cell, with unequal lost words on both routes. The
matrix unit from row 178 to row 8 contributes a nonzero off-diagonal
output entry even though both output words are shared across routes and
cells. A matrix unit connecting the two cells vanishes when both routes
distinguish its endpoints by their erased words. These are separate
effects. For the equal-amplitude encoding across corresponding rows
of both cells, the decoder adds the two disjoint packed blocks. The
[two-cell check](../../scripts/physics/CrossCellCheck.lean) verifies every
output entry on every logical matrix unit.

The capacity comparison changes both within-cell and cross-cell
overlap, and the upper bound uses the reversal inside the main cell.
The crop proof uses one pass of small-fibre
elimination. A next test is to prune repeatedly using fibre sizes
relative to the surviving support on a larger crop, then bound the
remaining multicell channel directly if several large cells survive.

~~~sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Physics.CrossCellRecovery
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/physics/CrossCell.lean
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean scripts/physics/CrossCellCheck.lean
~~~
