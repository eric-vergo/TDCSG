# Fivefold tile placements, markings and erasure

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

A tile placement records a prototile index and a motion modulo the symmetries
specified at that index. Its support is the resulting set of points. This
distinction gives an exact count of markings over a fixed support and lets us
compare recovery from marked observations with recovery from supports alone.
[Mathlib's pinned Tile module](https://raw.githubusercontent.com/leanprover-community/mathlib4/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Tiling/Tile.lean) ·
[TDCSG.Tiling](../../TDCSG/Tiling.lean)

## Closed rhombs from four observations

Let $d_j=e^{2\pi i j/5}$ for $j\in\mathbb Z/5$. The palette has ten indices
$i<j$ and uses translations of the convex hull of
$\{0,d_i,d_j,d_i+d_j\}$. At each index all stabilizing translations count
as symmetries. For a supplied set of sites $S$, the four-corner test detects a
closed rhomb when a translate of its four corners lies in $S$. Every detected
set has a placement, obtained by ordering its two directions and translating
from its base vertex. The chosen placement depends only on the detected
closed set, even when the supplying site sets differ. Every placement is
compact and convex with nonempty interior and equals the closure of its
interior. [`Rhombs.card_shape`, `exists_placement`, `place_eq_iff` and
`closure_interior`](../../TDCSG/Tiling/Rhombs.lean)

Both one-sided Penrose limits give locally finite plane coverings. The interior
of each rhomb misses every other closed rhomb. Two distinct rhombs can meet
along a whole unit edge or at a vertex, and the supplying sites on each
rhomb are exactly its four corners. Any rhomb meeting the closed ball of
radius $R$ about zero lies inside the ball of radius $R+4$. Hence agreement
of site sets on the larger ball gives equality of the placement patches
meeting the smaller ball, including tiles that cross its boundary. These
patches are finite for both one-sided tilings.
[`Rhombs.penroseSide_placements`, `corners`, `faces`, `finite_patch` and
`patch_eq_of_inter_eq`](../../TDCSG/Tiling/Rhombs.lean) ·
[Four-corner tiling theorem](../../TDCSG/Walls/PentagridTiling.lean) ·
[Mazáč, rhombic Penrose tilings](https://journals.iucr.org/a/issues/2023/05/00/nv5007/)

The exterior construction starts from four consecutive uncoloured observations
at $9$, each with its prescribed budget and scale. It intersects observations
two stages apart, tests all five unit neighbours in each of the two
intersections, and rescales the resulting sets into four layers.
For every fixed $R$, one stage threshold works for every disk radius $r>0$.
At each later stage $k$ the detected placements meeting the radius-$R$ ball
equal those of the one-sided limit of parity $k$. The corresponding
interior-orbit transport theorem prescribes crops and carries their vertices
into an orbit. Selecting a tiling from an unfiltered interior orbit remains
a separate problem. [`Rhombs.eventually_observerPenrose_patch`](../../TDCSG/Tiling/Rhombs.lean) ·
[Exterior observation](walls-observer-penrose.md) ·
[Interior transport](walls-penrose-transport.md)

## Markings over one support

Suppose a group $G$ acts on a set $X$. Let $P_i\subseteq X$ be the carrier
of prototile $i$, $K_i$ its set stabilizer, and $H_i\le K_i$ its specified
symmetries. Fix a motion
$g\in G$. The placements at index $i$ with support $gP_i$ are in bijection
with the left cosets $K_i/H_i$. A coset $aH_i$ gives the placement represented
by $ga$. Any other representative $x$ carrying $P_i$ to $gP_i$ satisfies
$g^{-1}x\in K_i$, and equality of placements means the two representatives
differ on the right by an element of $H_i$. The quotient is a set of cosets
and allows nonnormal $H_i$. The count is $[K_i:H_i]$, with the Lean
natural-cardinality convention giving zero for an infinite fibre. In
particular, the support and index determine a unique placement exactly when
$H_i=K_i$. Forgetting the index gives a disjoint union over indices.
[`Marking.placed_eq_iff`, `equiv`, `card_fibre`, `unique_iff`,
`supportEquiv` and `card_const`](../../TDCSG/Tiling/Marking.lean)

For the finite example, $G$ permutes four points, the carrier is $\{0,1,2\}$,
$K$ fixes the exterior point $3$, and $H$ also fixes the distinguished point
$0$. The six elements of $K$ can send $0$ to any of three points and give
two representatives for each choice. Conjugating the swap of $1,2$ by the
swap of $0,1$ shows that $H$ is nonnormal in $K$. Two copies of this prototile
at distinct indices give three markings per index and six placements per
support. The two panels below depict the fivefold geometry and this separate
finite fibre. At a fixed rhomb index the palette uses $H_i=K_i$, so there is
one placement over a realized support.
[`Marking.ThreePoint.not_normal`, `card_at_index` and
`card_support`](../../TDCSG/Tiling/MarkingExample.lean)

![Five closed unit rhombs sharing a vertex, alongside a separate example with three markings at each of two indices over a single support.](../figures/tiling/tiling-foundation.svg)

## When a disk turn preserves the closed tile

Let $S\subseteq\mathbb C$ be closed and let $D=\overline B(c,r)$. Write $\rho$
for the unrestricted turn of order $n$ about $c$. The disk turn acts by $\rho$
on $D$ and fixes its exterior. Its image of $S$ is
$\rho(S\cap D)\cup(S\setminus D)$. The first part is closed. The closure of
the second part stays in $S$, and its points outside $D$ already lie in the
image. Thus the image is closed exactly when
$$
\overline{S\setminus D}\cap D\ \subseteq\ \rho(S\cap D).
$$
Consider the rhomb based at zero in directions $d_0,d_1$. It meets the left
unit disk centred at $-1$ only at zero. The open edge from zero to one
stays fixed and has zero as a limit point. For every $n>1$ the turn moves the
corner at zero, so the criterion fails and the image cannot represent a
placement in the closed rhomb palette.
[`Motion.image_diskRotation`, `isClosed_image_diskRotation_iff`,
`tangent_inter_leftDisk`, `not_isClosed_image_tangent` and
`image_tangent_ne`](../../TDCSG/Tiling/Motion.lean)

For a word of signed turns, suppose the image of an entire region after
each prefix is either contained in the next letter's closed disk or
disjoint from it. A boundary point counts as inside. Deleting the inactive
letters gives one unrestricted word that agrees with the disk word on the
region and acts by an isometry. This follows by induction on the word using
the common answer to each disk test. At order five the unrestricted word
shifts both direction indices by the same amount modulo five and acts
affinely on the four corners and their convex hull. This suffices to
transport any placement contained in the tested region into the same
palette. A detected tile remains detected among the transported sites,
even when the original site set extends outside the tested region. In
particular, the same tangent rhomb moves rigidly under the left fivefold
turn for $r\ge3$.
[`Motion.UniformTests.exists_isometry`, `globalWord_image_gridRhomb`,
`UniformTests.image_mem_rhombTiles`, `UniformTests.image_placement`
and `image_tangent_of_three_le`](../../TDCSG/Tiling/Motion.lean)

At radius one, the word `[.a, .aInv]` applies the left fivefold turn and then
its inverse, returning the tangent rhomb to itself. The first disk test has
different answers at zero and one, so uniformity is only a sufficient
condition for transport. [`cancelling_word_at_rim`](../../scripts/reviews/TilingReview.lean)

## From a table of placements to a patch code

Fix a common palette, an address set $S$, a known erased subset $J\subseteq S$,
and an observation $o$ taking a placed tile to a symbol in $A$. A table
$t_{b,i}(j)$ assigns a tile to each address $j$ in each row, with logical
letter $b\in L$ and sample $i\in I$. Restricting $o\circ t_{b,i}$ to $J$ and
$S\setminus J$ gives the two registers of a `Code.Patch`. For finite $I$
with decidable equality of erased patterns, `Patch.Correctable` holds
exactly under the following two conditions.

1. If two rows have equal observations at every retained address, their
   pairs $(b,i)$ are equal.
2. For every erased pattern $e\colon J\to A$, the count of samples $i$ with
   $o(t_{b,i}(j))=e(j)$ at every $j\in J$ is independent of $b$.

Function extensionality identifies pointwise equality with pattern equality
and gives a bijection between the corresponding sample fibres. A bijection
of addresses, carrying the rows and erased subset together, preserves
both conditions. [`Readout.patch`, `correctable_iff` and
`correctable_reindex_iff`](../../TDCSG/Tiling/Readout.lean)

For recovery also take $L$ finite, $I$ nonempty, the erased pattern alphabet
finite, and equality of retained patterns decidable. Classically, finite
addresses and a finite symbol alphabet supply these pattern instances. The encoder
superposes each letter's rows with amplitude $x_b/\sqrt{|I|}$. Match the
sample fibres of each letter to those of a reference letter, separately for
each erased pattern. The matches induce permutations $\sigma_b$ of $I$.
A retained pattern then identifies the basis pair $(b,i)$ where the original
row was $(b,\sigma_b(i))$. The relabelled state factors into the logical
input and a fixed state on the lost register and the decoder's sample
register. Tracing out the latter restores every matrix entry of
$|x\rangle\langle y|$. The decoder receives the retained register alone
and uses the fixed table. The proof gives a sufficient criterion for this
uniform construction. The table and its address registration are inputs.
Tiling legality and production by disk motions require separate hypotheses.
[`Readout.recover`](../../TDCSG/Tiling/Readout.lean) ·
[`Patch.Correctable.unpack_encode`, `knill_laflamme` and
`recover`](../../TDCSG/Physics/CodePatch.lean) ·
[Knill and Laflamme](https://arxiv.org/abs/quant-ph/9604034) ·
[Li and Boyle's Penrose code](https://arxiv.org/abs/2311.13040)

## Two observations of the same three sites

Use two identically shaped singleton prototiles with distinct indices.
Every row covers the same three sites by singleton placements. For logical
bit $b$ and sample bit $i$, the erased mark is $i$ and the two retained
marks are $(i,b\oplus i)$. The erased counts agree, and the retained pair
determines the row. With support as the symbol, every row gives the same
full pattern $s_0$ with $s_0(j)=\{j\}$. Substituting support into
`Patch.encode` merges amplitudes and sends both basis inputs to the same
array. In this example the two sample amplitudes add at one coordinate,
so this alternative encoder is unnormalized on the basis states.
[`Readout.Marks.markedPatch_correctable`, `support_comp_rows`,
`supportPatch_not_correctable` and
`supportPatch_encode_ket_eq`](../../TDCSG/Tiling/ReadoutMarks.lean)

The fixed marked encoder also admits a physical loss test. Copy the full
support pattern of each row into an additional basis register and trace
out both mark registers. The copy factors as the ket $|s_0\rangle$ times
the original marked amplitudes. By the marked encoder's isometry, the
remaining operator on input $|x\rangle\langle y|$ is
$\langle y,x\rangle|s_0\rangle\langle s_0|$. Both logical basis states
therefore have the same normalized output and the cross terms vanish.
Even the full support register admits no exact decoder for this channel.
[`Readout.Marks.encodeWithSupport_eq_sum`, `traceMarks_eq`,
`traceMarks_ket` and `no_recovery_traceMarks`](../../TDCSG/Tiling/ReadoutMarks.lean)

## Reproduction

```sh
lake build TDCSG.Tiling TDCSG
lake env lean scripts/reviews/TilingReview.lean
lake env lean --run scripts/plates/TilingPlate.lean --check
```

The plate script checks permutation counts against the Lean fibre theorems
and compares the SVG byte for byte. The rounded coordinates draw the rhombs.
The geometric statements use the exact fifth roots. Axiom checks through
the public import show only `propext`, `Classical.choice` and
`Quot.sound`. [Independent checks](../../scripts/reviews/TilingReview.lean) ·
[Plate script](../../scripts/plates/TilingPlate.lean)
