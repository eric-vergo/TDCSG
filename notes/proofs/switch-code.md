# Singleton erasure on binary switch walks

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Read an initial binary word on $m$ sites, then flip one site per step,
using each site twice in any order. Record the word just before each
flip. A code may use **any subset** of the resulting words, with
arbitrary complex amplitudes. If a $k$-dimensional code with $k\ge3$
corrects the loss of any one known site, then
$$
2k\le m.
$$
For every $m\ge6$ the best dimension over all such walks is
$\lfloor m/2\rfloor$. The order can matter for a particular walk.

[Main theorem](../../TDCSG/Tiling/SwitchCodeBound.lean) ·
`TDCSG.Tiling.SwitchCode.dimension_le` · `walk_dimension_le` ·
[Downstream checks](../../scripts/tiling/SwitchCode.lean)

## Register and tests

The physical space consists of $m$ binary tensor factors. One isometry
$V$ encodes all logical states. There is no register for the position
of a visit. If a word occurs several times it still labels just one
basis vector. The decoder can depend on the missing site. For a word
$w$, write $X_w=(V_i(w))_{i=1}^k$ as a row. Orthonormal columns give
$\sum_w X_w^*X_w=I$.

[Exact recovery](../../TDCSG/Tiling/DistanceRecovery.lean) implies that
each of the four matrix units of a lost bit compresses to a scalar.
For the diagonal units one sums $X_w^*X_w$ over a side of that bit.
For an off-diagonal unit one sums $X_w^*X_{w'}$ over ordered pairs
agreeing elsewhere. Both tests are necessary in the proof.
See [Knill and Laflamme](https://arxiv.org/abs/quant-ph/9604034)
for the general criterion and [Li and Boyle](https://arxiv.org/abs/2311.13040)
for a comparison with erasures in tiling codes. The present bound uses
only the finite word support and the checked matrix tests.

## A hypothetical violation has no shortcuts

[Projection](../../TDCSG/Tiling/SwitchCodeProjection.lean) ·
[Fixed sites](../../TDCSG/Tiling/SwitchCodeReduction.lean) ·
[Intervals](../../TDCSG/Tiling/SwitchCodeSpacing.lean)

Discard bits fixed on the occupied words. Keep the order of the remaining
switches. Each projected word is read just before the next retained switch,
wrapping to the first if needed. Padding by the fixed values embeds the
smaller basis and commutes with replacing any retained bit. Thus all
four matrix tests transfer and $k$ stays the same. Write $m$ for the
reduced width and assume $m<2k$.

Label the two switches of a bit by the value immediately before each.
Between them, count rows starting just after the first switch and ending
just before the second. This interval reads an entire side. Its scalar
compression is nonzero since that side is occupied. Rank therefore
requires at least $k$ distinct words. An interval of length $k$ has
linearly independent amplitude rows, even though injectivity of the
whole table is still unknown.

Rotate the starting point to the beginning of a shorter arc of length
$1\le l\le m$. Its switches have indices $0,\ldots,l-1$. A switch at
$i<k$ with $l\le i+k$ cannot have its mate inside. At least one such
index exists, so the endpoints differ. This excludes repeated words.
For $l\ge2$ there are at least two such indices unless
$l=m=2k-1$. Thus any nonadjacent pair differing at just one bit has
this exceptional length. Its changed bit occurs at $k-1$ on both arcs,
so the two switches of that bit are diametrically opposite.

In this exceptional arc the switches at $k-2$ and $k-3$ both have mates
inside. Spacing forces those mates to be at $2k-2$ and $2k-3$,
respectively. Both intervals are tight. The bit at $k-3$ can have only
local pairs since its switches are $k$ apart. Let $A,B$ be the amplitude
rows before and after its first switch and $C,D$ those before and after
its second. Its off-diagonal test is
$$
A^*B+D^*C=0.
$$
Indeed the sum is scalar of rank at most two, while $k>2$.
Independence of $B,C$ forces $D=0$, contradicting the tight interval
starting at the switch $k-2$. This proves `Short.local_of_short`.

## Counting lines of amplitudes

[Local cancellation](../../TDCSG/Tiling/SwitchCodeLocal.lean) ·
[Affine functions](../../TDCSG/Tiling/SwitchCodeAffine.lean) ·
[Induced cycle bound](../../TDCSG/Tiling/SwitchCode.lean)

Group occupied positions by the complex line spanned by their amplitude
row. On each line $R$ count its positions plus the number followed by
an empty position. Call the result $q_R$. The total is at most $2m$,
since each extra count uses a distinct empty position.

At every occupied position with an occupied successor the same
off-diagonal cancellation shows that the row just after the opposite
switch is nonzero on the same line. This operation on positions,
called `turn` in Lean, is a permutation. No nonempty part of one line
can be closed under it. Otherwise its indicator has opposite jumps
at the two switches of each bit. Subtract the linear combination of bit
functions with matching jumps. What remains is constant. Such an
indicator compresses to a scalar, whereas the sum over the chosen
positions has positive rank one.

Consequently $q_R\ge |R|+1\ge2$. If $q_R<4$, either the line has just
one position or it has two and a turn connects them. In the latter
case both positions agree on the switched bit. In either case some
active bit has an entire side missing from this line.

## Rank of a diagonal relation

[Grouping](../../TDCSG/Tiling/SwitchCodeRays.lean) ·
[Rank calculation](../../TDCSG/Tiling/SwitchCodeRank.lean)

Take one representative row of each of the $r$ lines to form an
$r\times k$ matrix $M$. Weighting each row by the sum of squared
coefficient magnitudes on its line gives
$M^*\operatorname{diag}(p)M=I$. In particular $M$ has rank $k$.
The compression of a side missing from $R$ gives a second diagonal
weight with zero entry there and compression $cI$, $c\ne0$.
Subtract $cp$ to obtain a diagonal relation nonzero at $R$.

A single complex linear combination of these relations is nonzero at
all lines with $q_R<4$. At each step avoid the finitely many coefficients
that would cancel a required entry. Denote the resulting diagonal by
$D$ and its rank by $s$. From $M^*DM=0$ and the rank inequality for
products,
$$
k+s-r\le\operatorname{rank}(M^*D)\le r-k.
$$
Hence $4k\le4r-2s\le\sum_R q_R\le2m$, contradicting the proposed
violation. This argument requires no sign choice for the diagonal
relation.

## Tests and scope

- `SwitchCodeCheck.sharp` verifies the [antipodal encoder](pattern-capacity.md)
  against the hypotheses for every $m\ge6$. It uses complementary word
  pairs from every second class.
- `changed_optimum` interchanges positions 6 and 7 of the twelve
  switches at width six, numbered from zero. The new word at row 7 is
  absent from the original table. The same encoder still attains
  dimension three. `shortcut` exhibits six distinct rows with a nonlocal
  pair. `repeats` checks a walk revisiting its initial row.
- `affine_bound` applies the [covering walk](../../TDCSG/Tensor/CutDiscrepancyGeometry.lean)
  to every planar partition menu of the specified crossing construction
  on one placement. A [sensor installation](switch-synthesis.md) reading
  such a walk inherits the bound for codes on the binary readings.
  Neither realization supplies the coherent encoder.

This proof leaves $k=2$ separate because a sum of two outer products can
be a nonzero scalar matrix there. At equality $m=2k$ the short-arc
argument also loses its strict inequality. A next test is to classify
which non-antipodal tables admit equality and whether every optimal code
uses a subset of complementary pairs.
