# Which ordered fivefold tables attain the site bound?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $m>0$ and take a common motion and observation radius $r$ at least
the fivefold necklace radius. Write $s=1/[2(2m+1)]$. Packet $i$ is the
closed physical disk about $-2is$ of radius $s^2/[8(r+1)]$, for
$0\le i<2m$. Disclose an internal erasure $E$ with arbitrarily large
holes. Each of the $m$ surviving sites reads membership in chart zero
for every seed in every packet. A fixed binary mask may complement each
column. These are the [registered packets](../../TDCSG/Walls/AdaptiveRowGeometry.lean)
of the [sharp site bound](../../TDCSG/Walls/AdaptiveRow.lean).

**Classification.** For a prescribed binary table with $2m$ distinct
rows in this order, such an installation exists exactly when the rows
are the successive states of a walk flipping each coordinate twice.
Include the edge from the last row to the first. Every edge flips
exactly one coordinate. The table determines the position of each
switch uniquely when labelled by the coordinate and its departing bit.
See [SwitchTable](../../TDCSG/Walls/SwitchTable.lean), in particular
`installed_iff`, `center_switches`, `Directed.unique_change` and
`Directed.eq_walk`.

**Necessity.** The proof of `switches` works on arbitrary monotone
offsets of span less than two, including contacts. Two edges with the
same directed change in one column would give four alternating readings
in order, rotating the four endpoints if the second edge wraps.
The [short segment lemma](../../TDCSG/Walls/AdaptiveReadoutBasic.lean)
excludes this. Pick one change per edge. These $2m$ directed changes
exhaust all $2m$ possibilities. Any additional change on an edge must
therefore occur on a different edge as well, a contradiction. Starting
at row zero and applying the resulting changes recovers the table.

**Realization.** Use the [tensor walk](../../TDCSG/Tensor/CutDiscrepancyWalk.lean)
with an arbitrary starting word and arbitrary switch positions. For
switches at $a<b$ in one column, complement by its starting bit. The
resulting reading is one exactly at $a<i\le b$.
[AdaptiveRow.interval_test](../../TDCSG/Walls/AdaptiveRowGeometry.lean)
installs this interval on the full packets outside $E$. The sites have
weight-zero labels and are distinct because their switch positions
are disjoint. This direction, `install`, allows repeated rows.

**Further loss.** For $i<k$, two records after installation agree on
the retained sites precisely when every retained coordinate occurs
twice or zero times in the block $[i,k)$. In particular, losing one
site identifies the ends of exactly its two edges among adjacent
packets. It can also identify distant packets. See
`Installed.collision_iff` and `Installed.adjacent_iff`.

At $r=4$ the [six-packet test](../../scripts/walls/SwitchTable.lean) uses
switch order $012102$ and rows
$000,100,110,111,101,001$. Losing coordinate two merges rows one and
four as well as the wrap pair, with indices starting at zero. The
[standard table](../../TDCSG/Tiling/PatternSynthesisBasic.lean)
has complementary rows one and four, a property preserved by column
permutations and complements. The new table lacks it. As controls,
$0011$ returns to the initial state after two switches, and a constant
one-column table can be installed but cannot be a double occurrence
walk. Thus the distinctness hypothesis matters.

The edge labels give a double occurrence word in the sense of
[Courcelle](https://www.labri.fr/perso/courcell/Textes/CircleGraphsFinalVersion.pdf).
Compare the transition counts of [Flahive, §1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v15i1r128/pdf/),
whose cyclic Gray codes visit all words. Here the count two follows
from disk geometry and separation on $2m$ packets. The proof uses
neither external theorem. The [affine realization](switch-synthesis.md)
works for every such walk, even with repeated rows. For a set
of $2m$ distinct words, an exact stable menu on one fivefold
necklace orbit exists precisely when some ordering of the words
can be installed here. The least internal crop radius across
these tables remains open.
