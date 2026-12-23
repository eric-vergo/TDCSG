# Independent review of spin sections and shortest routes

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

I found no gap in the Lean results or in the written bounds for the regular-polygon family
with even $m\ge2$. The nine-site result is proved in Lean. The arbitrary-even-$m$ result
has a written proof and finite checks. Lean still needs the general polygon register,
the reflection lower-bound assembly, and the six-column construction with its transported
active sets. [Spin sections](physics-spin-section.md) ·
[Route spectrum](physics-route-spectrum.md) · [Physics overview](../physics.md)

## Spin sections

`Tree.spanning_iff` needs a spanning tree containing two distinct cycles. Extra turns
can overlap arbitrarily. The all-even, even-size obstruction uses the total phase and
the full symmetric position group. The tree fibre formula requires that the allowed
turns themselves form the tree. For an all-odd spanning tree, the alternating positions
and unrestricted sign masks give the old frame ratios. An added even cycle has a fixed
site since the register size is odd. `correct_turn` uses that site and the spare sites
available at size at least five to cancel the added turn's residual phase. The transfer
criterion assumes every row with the prescribed product is available, as the uniform-row
counterexample requires. The actual one-joint `hinge` theorem chooses a word for each
attainable position and checks composition on every spinor at each registered site.
[Spanning criterion](../../TDCSG/Physics/SpinSectionSpanning.lean) ·
[Correction](../../TDCSG/Physics/SpinSectionCorrection.lean) ·
[Transfer](../../TDCSG/Physics/SpinSectionTransfer.lean) ·
[Physical hinge](../../TDCSG/Physics/SpinSectionHinge.lean)

The existing executable replay produced 192 lifts over 24 position permutations and
eight uniform lifts over four permutations. Both uniform lifts of $(01)(23)$ square
to minus one. The new downstream controls include a section on the even–even square
and hexagon, and an identity-row fibre test in the different two-square action. One
quarter turn at a single input fails that fibre test. Two opposite quarter turns
at distinct inputs pass. [Spin replay](../../scripts/physics/SpinSection.lean) ·
[Downstream controls](../../scripts/reviews/RouteReview.lean)

## Nine-site route minimum

`Minimum` compares the positions on the register and quantifies over all shortest
word families. The coverage statement is on full spin fibres relative to one reference.
`tied_of_shortest` applies to arbitrary shortest words and their full-revolution edits.
Together with the exclusive even masks it rules out every nine-route menu.
`spelling_optimal` gives the positional twelve-turn minimum with exponents restricted
to $\pm1$. The executable search independently enumerated alternating words with
nonzero residue exponents by joining two position tables. No word of length at most
ten attained the target. At eleven there were 45 normalized spellings. Twenty-five have
one distinct nonjoint right input arriving at the joint after a right block. Twenty
have two, and all ten possible arrival pairs occur. The spelling counts are executable
evidence. The fresh kernel controls also exercise the odd-girth test with a repeated
comparison and rule out every menu of nine shortest words.
[Minimum and exclusive masks](../../TDCSG/Physics/RouteSpectrumTen.lean) ·
[Search and downstream controls](../../scripts/reviews/RouteReview.lean)

## General even size

For the lower bound, after merging same-center blocks and removing zero residues,
a word of at most $6m-1$ blocks has at most $3m$ right blocks. If its total right
exponent is nonzero modulo $2m+2$, every one of the $2m+1$ fixed right-exclusive
inputs must have arrived at the joint. At most two left inputs can occupy their
original moving slots, giving at least $2m-2$ further arrivals and a contradiction.
The target sign and the even total right exponent then force an even total left
exponent. The residual reflection in the left frame has no fixed points and forces
$3m$ right blocks by `three_per_swap`. Alternation forces the full block minimum.
At equality the $2m$ left inputs use at least that many distinct arrivals. At most
$m$ right-exclusive inputs have arrived, and the rest have identical signs relative
to the constructed reference. The even witness supported on exactly $m$ right inputs
can be accepted only when precisely those inputs are excluded from the tied set.
[Slot claims](../../TDCSG/Physics/RouteSpectrumSlots.lean) ·
[Written bound](physics-route-spectrum.md#unbounded-family--written-lower-bound)

For the upper bound the right joint visits moving slots $0,h,k,0,h,k,0$ in each
group. In the left frame the slots $a,b,3-a,3-b,a,b$ implement the two swaps,
and the intervening exponents telescope to total left shift $-2$. A temporary
excursion starts and ends at the same slot in the other disk's moving frame.
The representative differences in the table telescope as integers, so the excursion
contributes zero signed turns on that disk. This yields a common full-fibre reference
for the fixed left order. At an internal joint passage, the two successive active
sets differ at every label except the one passing through. Their sum gives the
sign edit used in `switches_suffice`. Every left input and every selected right
input has such a passage. The even-parity condition and equality on the unused
$m+1$ inputs leave a mask space of dimension $3m$.
[Switch test](../../TDCSG/Physics/RouteSpectrum.lean) ·
[Written construction](physics-route-spectrum.md#unbounded-family--written-construction)

A separate integer simulation traced positions, signed powers, and joint passages
for all 10, 126, 1,716 and 24,310 subsets at $m=2,4,6,8$. It varied the pairing
orders and, at $m=4,6$, the intermediate even slots. At each block it built a
binary column of the active input labels and eliminated by highest set bit.
The ranks were 6, 12, 18 and 24, respectively, with all columns even and constant
on the unused right inputs. These checks cover the explicit construction.
Only the nine-site search exhausts normalized words up to the stated block minimum. The new Lean control
`even_witness_for_uniform` also checks that the abstract majority argument can use
an even witness for odd $m$ by complementing inside the monitored set. The physical
six-column construction still pairs the $m$ swaps and uses even $m$.

## Replay

I freshly elaborated all 26 track modules and both public entry points in a
private build directory, using the normal build for unrelated imports. The two existing
scripts and the new `import TDCSG` script passed. Their 95 axiom reports used only
`propext`, `Classical.choice`, `Quot.sound`, or no axioms. This review checked
re-elaboration and downstream behavior. The coordinator owns kernel replay.

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build +TDCSG.Physics.SpinSection +TDCSG.Physics.RouteSpectrum +TDCSG
caffeinate -i lake env lean --run scripts/physics/SpinSection.lean
caffeinate -i lake env lean scripts/physics/RouteSpectrum.lean
caffeinate -i lake env lean --run scripts/reviews/RouteReview.lean
```

The reflection argument extracts a route-cost bound from labels reaching the joint.
The same arrival count can be tested on other positional targets by replacing the
pair score with a score for their cycles in the moving frame. The next test for
this family is to prove the six-column table as a positional permutation with
per-label signed totals and a joint-passage statement, then apply the existing
local-to-global coverage theorem.
