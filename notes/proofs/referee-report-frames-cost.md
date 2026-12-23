# Referee report on hinge frames and square lift costs

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [hinge comparison](physics-hinge-frames.md) and [cost census](physics-lift-cost.md)
agree with the Lean sources, [§6.13](../physics.md#613-can-a-word-move-the-sites-and-still-choose-the-spin-signs)
and both author replays. The [independent replay](../../scripts/reviews/FramesCostReview.lean)
adds a full-fibre comparison with the smooth square and a sharp bound on the
difference between the two costs. Its names below are in
`TDCSG.Physics.FramesCostReview`.

## One joint and two joints

A [strict hinge](../../TDCSG/Physics/HingeSpinBasic.lean) has distinct labels,
positive common radius, no rim sites and two complete active cycles covering
the register with a unique joint. The normalized displacement field is nonzero
and consistent across that joint. An active centre forces an order-one cycle,
where the field is one. In multiplication order `undo w ++ u` acts by $u$
first. If the two words agree on positions, this relative word fixes every
label, and the field forces both affine-frame coordinates to acquire the same
sign. [Uniqueness and counting](../../TDCSG/Physics/HingeFrames.lean) concern
the registered fibres. Outside the register the plane actions may differ.

For each attainable permutation on $n$ sites the count is $2^n$ if either
order is odd and $2^{n-1}$ otherwise. Fresh Lean tests gave 64 over every
permutation of the $(4,3)$ example and four over every permutation of a
strict $(2,2)$ example at radius two with sites $0,-2,2$.

With [two quarter turns](../../TDCSG/Physics/HingeFramesObstruction.lean)
the two single-disk paths from $i$ to $-i$ have opposite squared phases.
The right turn acts first in $(AB)^5$. From $-i$ there are ten active steps,
and from each other label there are six. All positions return with squared
phase $-1$. `Bridge.no_field` rules out any nonvanishing transported field
of the required kind.

## Comparison with the smooth square

`Bridge.compare` takes a chronological word with both smooth orientations
positive, reverses its list for the hard word and keeps the labels.
The hard position is $2\overline z-1$ for smooth position $z$.
The hard phase is the conjugate of the smooth amplitude starting at one.
`Bridge.pairs` transfers the [pair loop](../../TDCSG/Smoothing/SquareLiftWords.lean)
to a hard return with phases $-i,i$ on any ordered pair and one elsewhere.

For every [smooth profile](../../TDCSG/Smoothing/SquareLift.lean) satisfying
`Profile` and every fixed pair of orientations, `Bridge.action_eq` identifies
the sets of realizable actions. The hard action at input $j$ uses the matrix
$\operatorname{diag}(\overline{s_j},s_j)$ between the affine frames for the
input and output sites, for smooth phase $s_j$. Both coordinates are tested
on every vector. Signed powers expand modulo eight. This comparison allows
different words and gives no length correspondence or equality off the sites.

The exact integer search finds 122,880 actions, 120 permutations and 1,024
returns over the identity with 32 squared-phase patterns. These are replay
counts. A remaining Lean test is to prove that the return exponents modulo
eight are precisely the even vectors summing to zero modulo eight. Use the
two-colouring $(0,1,0,1,1,0)$ for parity, permutation sign for the sum and
`Bridge.pairs` to generate the differences.

## A quarter turn and a half turn

On the [shared clock](../../TDCSG/Physics/SharedClockSpinBasic.lean),
`Square.card_actions` proves 32 distinct restrictions over each permutation,
3,840 in total. A signed block permits any integer power. A single turn
permits only $\pm1$. The [certificate](../../TDCSG/Physics/LiftCostTable.lean)
checks the upper change along every allowed step and supplies a descending
step away from the identity. [Optimality](../../TDCSG/Physics/LiftCostOptimal.lean)
uses the inverse step with the sign increment pulled back through the suffix.
The left full-turn mask costs one block or four turns. A singleton relative
mask is impossible.

The independent breadth-first searches use exact coordinates $a+b/\sqrt2$
and all six images and eighth-turn residues. They multiply on the right
until the frontier empties. Only then are phases converted to the square
frames. All 7,680 distances matched. At block cost seven the counts of rows
with 16, 24 and 32 shortest lifts were 14, 4 and 6. All 18 longer rows
admit all 32 at minimum block cost. The [one-word test](../../TDCSG/Physics/LiftCostFamilies.lean)
uses full turns within existing blocks. For each of six rows with 24 shortest
lifts, [two families](../../TDCSG/Physics/LiftCostOverlap.lean) of 16 overlap
on eight. `Square.crossing_tests` checks the printed parity rule for $(3,5,1)$.

`Square.gap` proves that turn cost exceeds block cost by at most four.
Equality occurs exactly at $(x,y,z,m)=(1,2,3,4),(0,1,2,28),(3,0,1,8)$
in the five-bit code. The replay counts 968, 1,574, 1,111, 184 and 3 actions
at differences zero through four. The unique 14-turn target negates the
two bays over the identity and costs 12 blocks.

## Reproduction

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Physics.HingeFrames TDCSG.Physics.LiftCost TDCSG.Smoothing.SquareLift
lake env lean --run scripts/physics/HingeFrames.lean
lake env lean scripts/physics/LiftCost.lean
lake env lean --run scripts/reviews/FramesCostReview.lean
```

All 12 hinge-frame and lift-cost sources also passed direct elaboration.
Fresh imports checked 112 public declarations from those files and the
review script was reimported from its compiled output. Axiom checks used
at most `propext`, `Classical.choice` and `Quot.sound`.
