# Referee report on syndrome balls and disk excitation codes

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For admissible orders and positive radius, the open union contains an
open ball of point labels with a common syndrome for all disk words
exactly below the union threshold $T$. The same criterion holds for
measurable sets of positive planar area in the closed union. Below $T$,
one encoder and a decoder for each known erased register attain
entanglement fidelity $1-1/N$ for every fixed tuple of independent
disk words and every finite reference in the chosen logical basis.
[Article, Section 32](../walls.md#32-a-single-excitation-under-independent-disk-words) ·
[Syndrome ball guide](walls-syndrome-ball.md) ·
[Disk excitation guide](walls-disk-excitation.md)

## Common syndrome and the radius threshold

1. The defining equivalence makes a collision identify the input
   label, while agreement of the two words has the same truth value
   at every label. For a nonempty alphabet choose a reference label
   to apply the common-syndrome characterization of the finite
   Knill–Laflamme equations. The empty alphabet is vacuous in both
   formulations. Conversely, applying the equations to the family
   formed by two given permutations supplies the equivalence for
   that pair. This keeps the alphabet fixed as the error family varies.
2. A finite-orbit seed in an open set gives a nonempty open
   neighbourhood of finite orbits by stability. The mixed-order
   group is contained in the equal-order group at the least common
   multiple. This containing group is countable. The two rims
   have zero area, and the countable union of their preimages
   under the group has zero area by measure preservation. The
   open neighbourhood has positive area, so it contains a seed
   $q$ with finite orbit missing both rims.
3. The finite orbit of $q$ supplies one positive margin to both
   rims and one positive separation between distinct orbit points.
   On a sufficiently small ball about any such point each generator
   is either its unrestricted rotation or the identity. Products
   transport the ball with the same radius and a unit linear factor.
   The inverse case applies the forward formula at the inverse
   image centre, which is in the same orbit. Thus every group
   permutation has one affine formula on the ball about $q$.
4. Choose a second point $t\ne q$ in that ball. Its orbit is finite
   since the ball was kept inside the finite-orbit neighbourhood.
   A collision between images of a still smaller ball about $t$
   forces equality of the images of $t$, by the separation in
   its orbit and the isometry formulas. This in turn makes the
   images of $q$ equal, using the separation in the first orbit.
   Two distinct arguments determine the affine map, so the words
   agree throughout the first ball. Combining agreement with
   injectivity identifies the source label. The same reasoning
   from equality at any reference point of the smaller ball
   proves the reverse implication.
5. For the measure obstruction, an infinite orbit of any reference
   label yields countably many distinct images of that label. The
   syndrome condition makes the corresponding images of the whole
   set pairwise disjoint. Each is measurable as the preimage under
   the inverse permutation, and all have the same positive area.
   Invariance forces all of them into the compact closed union.
   Countable additivity contradicts its finite area. Thus every
   point in a positive-area syndrome set has finite orbit.
6. At or above $T$ all closed-union orbits are infinite. Below $T$
   the open union has a finite-orbit point, by the separate
   open-union threshold and nonemptiness at positive radius.
   These facts give both equivalences. In particular the open
   union can contain a syndrome ball even when every overlap seed
   already has infinite orbit. The case $(220,221)$ at $r=3/2$
   shows this distinction. The area argument applies to measurable
   subsets of the union and yields no obstruction solely from
   countability of an alphabet.
   [Exact threshold and local proof](../../TDCSG/Walls/SyndromeBall.lean)

## Decoder and fidelity

1. The syndrome ball is infinite and gives an injection of
   $\mathrm{Option}\,\mathbb N$, with one vacuum and countably
   many excitation labels. Choose the vacuum as the syndrome
   reference. For a corrupted label, any two explanations agree
   on its original symbol and the word's image of the vacuum.
   The encoder relabels the abstract single-excitation isometry
   with these sites and the physical error relabels each register
   by its own permutation. Both maps act linearly on basis
   amplitudes.
2. A successful explanation has one location among the survivors.
   Coordinatewise collision tests recover its location, logical
   label and vacuum image at each surviving position. Ties
   between word explanations give the same success tag and
   output. The syndrome's erased entry is padding, so the
   readout uses only the actual survivor tuple, the placement
   and the known erased position. If the excitation was erased,
   every survivor is a corrupted vacuum label. The collision rule
   precludes a successful explanation for this tuple.
3. For equal success outputs and tags, compare the corresponding
   reconstructed symbol and vacuum image at each survivor.
   The reverse direction of the collision rule proves equality
   of their observed tuples. The failure output tags the entire
   observed tuple, with the same erased-position padding.
   The logical success and failure flags and the sum-type tags
   separate the branches, so the assignment is injective on
   the full survivor basis. Its orthonormal extension is a genuine
   decoding isometry. The classical choice of an explanation
   specifies an exact mathematical map on basis labels.
   [Placement, relabeling and decoder](../../TDCSG/Walls/DiskExcitation.lean)
4. Slice at erased label $a$. Each of the $N-1$ surviving
   excitation terms enters the slice for the vacuum image at the
   lost position. Its decoded label is correct and its distinct
   position tag is orthogonal to the other position tags.
   The common environment therefore has squared norm $1-1/N$,
   and is independent of the original logical label. The term
   whose excitation was lost has norm squared $1/N$ and
   failure flag `none`. The erased label remains in the
   environment, rather than being supplied to the decoder.
   Projecting onto the correct logical label extracts just the
   success vector. Finite-reference weights sum to one, so
   the fidelity is its squared norm for every reference in
   the tested class.
5. At $N=1$ the successful sum is empty, the decoder sees the
   empty tuple, and the exact fidelity is zero. At larger $N$
   the guarantee is sharp because the identity tuple of errors
   reduces to the previously bounded erasure-only problem.
   The theorem uses a fixed tuple of register errors for the
   tested state. Its references are finite probability weights
   in the fixed logical basis, with square-root amplitudes in
   the reference state. Exact site labels are orthogonal
   counting-measure basis labels. Extending this calculation
   to coordinate noise, a larger reference model or placements
   without the collision rule requires separate analysis.
   [Decoder output and fidelity](../../TDCSG/Walls/DiskExcitationFidelity.lean) ·
   [Upper-bound review](referee-report-walls-infinite-erasure.md)

## Public verification

The [umbrella module](../../TDCSG/Walls.lean) exposes all three
modules through `import TDCSG`. Lean 4.36.0 completed all 9,540
jobs in `GIT_ALLOW_PROTOCOL=file caffeinate -i lake build TDCSG`.
The source cutoff was `dc9b0a2` with the reviewed lint fixes.
The disk excitation modules are lint-clean after localizing classical
scope, removing an unused decidable-equality assumption and making
the tag-injectivity cases explicit. The build replayed eight
existing unused-tactic warnings in `CriticalRadius/Eight`
and twelve in `CriticalRadius/Twelve`.

Twenty-four fresh `import TDCSG` examples tested both directions
of syndrome equivalence, local finite-orbit construction, mixed
orders with infinite overlap orbits below $T$, strict exclusion at
the threshold, the order-seven endpoint, a zero-area singleton
case, countable placements, physical relabeling, matching
explanations, the erased-entry padding, success and failure
readouts, coherent decoding in both cases, $N=1$, an equal-weight
two-label reference, branch norms at $N=4$, and the existence
theorem for arbitrary independent word tuples.

| Defining module | Theorems | Definitions | Inductives | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| SyndromeBall | 7 | 1 | 0 | 0 | 0 |
| DiskExcitation | 29 | 23 | 1 | 1 | 1 |
| DiskExcitationFidelity | 12 | 4 | 0 | 0 | 0 |
| Total | 48 | 28 | 1 | 1 | 1 |

All 79 public roots matched `#print axioms` entries and their
declaration kinds in leanexport 3.1.0. The dependency closure
contained 29,684 distinct theorem names, 8,535 definitions,
896 inductive types, 983 constructors and 898 recursors.
Both axiom inventories reported only `propext`,
`Classical.choice` and `Quot.sound`. The empty default kernel
accepted the stream through `leanchecker --from-export`.

## Reproducing the replay

Use the [scale report's replay recipe](referee-report-supercritical-scale.md#reproducing-the-replay)
with this defining-module selector.

```lean
  let selected (m : Name) := [
    `TDCSG.Walls.SyndromeBall, `TDCSG.Walls.DiskExcitation,
    `TDCSG.Walls.DiskExcitationFidelity].contains m
```
