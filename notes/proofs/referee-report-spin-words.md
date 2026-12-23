# Independent review of spin lifts and word costs

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [hinge](physics-lift-span.md), [adjacent squares](smoothing-square-extension.md)
and [cost comparison](resolution-synthesis.md) agree with the checked actions.
The [independent tests](../../scripts/reviews/SpinWordsReview.lean) import `TDCSG`
and use the namespace `TDCSG.SpinWordsReview`.

## Seven sites

`LiftSpan.edited_iff` tests the closed disk after the suffix to the right.
It needs positive radius and nonzero orders. `duplicate_rim` checks a zero
block and repeated inputs exactly on the rim. On the strict hinge the masks
compare full input spin fibres. `physical_lower_bound` checks the seven-block
minimum on the complex sites.

A shortest positional word has no zero residue or adjacent powers of the
same disk. Thus `Square.shortest_iff` covers arbitrary signed powers.
`route_eq` gives a common spin reference. By `route_iff`, `sizes` and
`cover_iff`, one, two and three distinct routes reach 32, 48 and 64 masks.
`exclusive_pair` proves that each mask $\{0,i\}$ for $i=1,2,3$ forces
the route using site $i$.
The different target in `six` and `control_spans` needs just one route.

For individual turns, cancelling an adjacent inverse at length at most
eight would violate the block bound. The reduced search in `eight_iff`
finds four words, giving three masks by `letter_iff`. Hence `mask_gap`
counts 61 masks available at seven blocks and absent through eight turns.
`TDCSG.Checks.Resolution.cost_units` uses $\{0,1\}$.

### Computational checks

The review script tracks signed active quarter-turn totals modulo eight
per input, in chronological order. These give the clockwise half-angle
phases in the moving frames by `spinLift_apply_affineFrame` and
`spinLiftPhase_mul`.

* `routes` retains every shortest path to each permutation, branching
  each nonzero residue $k$ into $k,k+4$. Of 5,040 permutations, 2,441
  have a spanning shortest route. Another 12 at seven blocks and 20
  at eight have full coverage. Each of these 32 has exactly three
  distinct families and no pair covers all 64 lifts.
* `turns` enumerates all words through seven turns from both the identity
  and $(0\,5\,6)$. Matching middle positions and subtracting the backward
  ticks covers every word through length fourteen. The 64 lifts first
  occur in counts **3, 22, 32, 7** at lengths **8, 10, 12, 14**.

These two censuses are computations. A useful next test is whether larger
hinges can require more than three shortest families.

## Six sites

`SquareExtension.mem_range_row_iff` requires an attained permutation.
Pair loops realize all even tick corrections of sum zero. The cross-ratio
and triple transport give 120 positions. `root_injective` and `card_action`
give 122,880 distinct complex actions for any `SquareLift.Profile` and
fixed orientations, including `order_three` and `order_four`.
`FramesCostReview.Bridge.action_eq` transfers the set of actions to sharp
fibres on those six sites, allowing different words.

For chronological `BABAA`, `exchange_constraints` tests local parity and
total independently. `exchange_examples` checks order four for
$(0,1,7,4,0,0)$ and eight for the word itself. Three vanishing pair sums
would contradict total four. Thus `no_multiplicative_section` applies,
and `exchange_histogram` gives 256 and 768 lifts respectively.
`Replay.squared_section_realized` and `Replay.squared_section_mul` apply
after squaring each phase.

The following are written arguments. A lap around a permutation cycle
cancels the colour offsets, leaving its quarter-turn sum. Reducing the
five free coordinates modulo two leaves 32 squared lifts per permutation
and 32 full lifts per squared lift. The finite tree argument needs one
attachment site per new cycle. When all cycles have even length and the
register has even size, commuting disjoint transpositions force a lift
of a transposition in any section to have constant signs on its fixed
sites. Its exchanged pair also has equal signs, contradicting odd parity.

## Reproduction

The nine source files and the commands below passed. The 60 public
theorems in those files and the script checks used only subsets of
`propext`, `Classical.choice` and `Quot.sound`.

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Physics.LiftSpan TDCSG.Smoothing.SquareExtension
lake env lean scripts/reviews/SpinWordsReview.lean
lake env lean scripts/physics/LiftSpan.lean
lake env lean --run scripts/smoothing/SquareExtension.lean
lake env lean scripts/continuation/Resolution.lean
lake env lean scripts/reviews/FramesCostReview.lean
awk 'BEGIN {print "import TDCSG"} /^namespace / {n=$2}
  /^theorem / {print "#print axioms " n "." $2}' \
  TDCSG/Physics/LiftSpan*.lean TDCSG/Smoothing/SquareExtension*.lean | lake env lean --stdin
```
