# How many sites must lie off a line?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**For logical dimension $k\ge2$, every line misses at least $4k-2$ sites.**
Two rows of the unit square lattice attain equality on the horizontal axis,
with the minimum $2k$ qubits and $8k$ distinct sites.
A qubit needs six sites off the line and a qutrit needs ten.
The full menu has at most $d+1$ words if $d$ sites are off the line.
This count is also sharp.

[Main theorems](../../TDCSG/Tensor/OffLine.lean) ·
[Construction](../../TDCSG/Tensor/OffLineStrip.lean) ·
[Public tests](../../scripts/tensor/OffLine.lean)

## The register

Use the [affine support model](capacity-synthesis.md). Each of $m$ bits
owns two links. An open half-plane must select one endpoint per link.
The bit is the exclusive-or of the two selected endpoint labels.
The sites and grouping stay fixed while the cut can vary with the word.
There is one basis state per word, with no extra record of its witness.

A single isometry into dimension $2^m$ must correct the erasure of any
one **qubit**. The decoder learns its location. The
[recovery theorem](../../TDCSG/Tiling/DistanceRecovery.lean) checks
scalar compression of every matrix unit on that qubit. For background
see [Knill and Laflamme](https://arxiv.org/abs/quant-ph/9604034) and the
[known-location channel of Grassl, Beth and Pellizzari](https://arxiv.org/abs/quant-ph/9610042).
The Lean argument uses the project's own proofs.

`Encodes.four_mul_le_offLine` counts addressed positions even if some
coordinates coincide. A zero line direction gives a singleton, covered
by the bound for any line through it. Under injective placement
`Carries.offLine` counts distinct points of the source. Thus
`Unlimited.offLine` requires infinitely many points outside every line.

## Why the bound holds

1. **Order the cuts.** In [`ordered_prefix`](../../TDCSG/Tensor/OffLineGeometry.lean),
   each link not parallel to the prescribed line uses at least one
   off-line endpoint. Let $r\le d$ count these links. With $d<2m$,
   some link lies on the line. Any valid projection separates its ends,
   so we can divide the projection by its value on the line direction.
   A simultaneous sign reversal leaves the word unchanged. Each link
   difference now has sign given by an affine function of one real
   parameter. Sort the finite roots, allowing ties, then put parallel
   links last. Each bit switches twice on this cyclic list. Positions
   $0,\ldots,r$ cover the whole menu. When $d\ge2m$, the ordinary
   [walk bound](cut-discrepancy.md) suffices for the count.
2. **Keep active bits.** Delete bits fixed on the actual support.
   [Padding them back](../../TDCSG/Tiling/SwitchCodeReduction.lean)
   preserves all matrix units at retained bits. Restrict the same
   geometric witnesses. This can only decrease $d$. Use $m,r$ for
   the resulting width and number of nonparallel links. Suppose
   $d+2<4k$. The width bound gives $m\ge2k$, so the final block has
   $s=2m-r\ge3$ parallel switches. Both values of each bit have nonzero
   scalar compression. Hence each needs at least $k$ contributing
   words. For paired switches $a<b$ the [rank inequality](../../TDCSG/Tensor/OffLineRank.lean)
   is $k\le\min(b,r)-a\le r+1-k$.
3. **Exclude shortcuts.** On an arc joining rows differing in at most
   one bit, at most one switch has its partner outside the arc. Any
   subset $W$ of that arc without a complete pair therefore satisfies
   $2|W|\le|\mathrm{arc}|+1$. For two available positions at distance
   $L\ge2$, take the first $\min(k,L)$ switches between them. The rank
   inequality keeps their partners out of this subset, giving $L\ge2k-1$.
   On the other arc take the final block and extend on its two sides
   by a total of $\min(k-1,r-L)$ available switches. Again no pair fits.
   Thus $2(s+\min(k-1,r-L))\le s+r-L+1$, impossible since $s\ge3$
   and $r-L\le2k-2$. For the unused rows, order the final switches
   as their partners occur in the available arc. On these $s$ bits,
   the available rows show prefixes of flips and the interior unused
   rows show proper nonempty suffixes. Two such suffixes differing
   in one bit are consecutive. A prefix and a proper suffix can differ
   in just one bit only if the prefix is empty or full. Agreement on
   the other bits then identifies the corresponding available endpoint. This proves [injectivity and locality](../../TDCSG/Tensor/OffLineLocality.lean)
   of the entire walk.
4. **Count amplitudes.** For $k\ge3$, the [switch-code inequality](switch-code.md)
   charges at least $4k$ positions, counting each occupied row and its
   successor if empty. All charges lie in $0,\ldots,r+1$. For $k=2$,
   the $s$ distinct partners must lie from $1$ through $r-2$.
   This forces $m=4,r=5$ and partners $1,2,3$ in order.
   The remaining switches pair $0$ and $4$. After permuting and
   complementing bits, the table is the eight-row interval table.
   [Parity rigidity](../../TDCSG/Tiling/PatternRigidityParity.lean)
   and antipodal pairing force one of the unavailable rows $6,7$ to
   be occupied. Both cases contradict the [short prefix](../../TDCSG/Tensor/OffLineBound.lean).

## Equality and controls

For $m=2k$ take links $i=0,\ldots,2m-1$ from $(-i-1,0)$ to
$(i+1,1)$, lowering the last two right endpoints to height zero.
The two extremes on the axis are $8k$ units apart. Every other
pair spans at most $8k-1$ horizontally and one unit vertically.
Pair links $j$ and $j+m$. Cut $q$ uses $y-x/(2q+1)>1/2$.
For every $0\le q\le2m-2$ it selects the right endpoints exactly for
$i<q$. These $2m-1$ words exhaust the menu by `words_sharp`.
For each $0\le j<k$ give amplitude $1/\sqrt2$ to cuts $2j$ and $2j+m$
in column $j$, zero elsewhere. These complementary pairs give the
[interval encoder](../../TDCSG/Tiling/PatternCapacityLower.lean).

In the [public tests](../../scripts/tensor/OffLine.lean), `lattice_width` and
`small_registers` check attainment, `tilted` and `five_points` check
obstructions, and `axis_only` and `trivial_message` separate the
dimension-one case. `strip_losses` excludes every loss of two or more
bits for these columns. `pair_losses` tests adjacent and separated bit
indices. For $k=2$ the columns pair $0000$ with $1111$ and
$1100$ with $0011$. Losing bits $0,1$ preserves a nonzero logical
cross term in the erased register, while losing $0,2$ reveals which
column was sent by the parity of those bits. Bit order is supplied. A physical crop deleting lattice vertices
would need its own channel.

The incoming comparison is the [affine width theorem](capacity-synthesis.md).
The obstruction applies unchanged to a tiling or a censored orbit with
only finitely many points outside one line. The construction uses chosen
vertices, labels, cuts and coherent preparation. The square tiling supplies
the vertices alone. A further test is to impose a fixed positive distance
from all cut boundaries while keeping unit row spacing and controlling
the physical span.
