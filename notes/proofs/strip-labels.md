# The same optimal encoders with different rank readings

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

At width $m=2k$, $k\ge2$, permuting labels on the
[optimal lattice strip](off-line.md) can remove information from
every admissible rank query while preserving **every** optimal
one-loss encoder. Raising one site instead admits new optimal
encoders and achieves the minimum off-axis cost for a complete menu.

## Three placements

Link $i$, for $0\le i<2m$, joins $(-i-1,0)$ to $(i+1,1)$, with
the last two positive endpoints lowered to the axis. Bit $j$ uses
links $j$ and $j+m$. Cut $r$ selects $y-x/(2r+1)>1/2$. Its word
has bit $j$ set exactly when $j<r\le j+m$.
For each chosen pair of bits $2i,2i+1$, exchange the two positive
endpoints in **both** halves. Let $d$ count chosen pairs.

| Placement | Sites off the axis | Available rows | Rank profiles | Reads for the profile |
|---|---:|---|---:|---:|
| Ordinary | $2m-2$ | $0$ through $2m-2$ | $4^k$ | $2k$ |
| $d$ exchanges | $2m-2$ | Ordinary rows agreeing within each chosen pair | $3^d4^{k-d}$ | $2k-d$ |
| All pairs exchanged | $2m-2$ | Even rows | $3^k$ | $k$ |
| Ordinary with $(2m-1,0)$ raised to $(2m-1,1)$ | $2m-1$ | $0$ through $2m-1$ | $4^k$ | $2k$ |

A profile lists the flattening rank of a hidden binary term at each
labelled admissible half-plane. Reads are fixed in advance. Identifying
the term is possible exactly in the rows of this table with $4^k$
profiles. The [geometry proofs](../../TDCSG/Tensor/StripLabelsGeometry.lean)
lift the [reviewed strip results](../../scripts/reviews/LineRankReview.lean).
The sharp bounds follow from the off-line code inequality and the
bound of one more word than off-axis sites. The raised strip has
strict witnesses for every row. The whole menu persists under small
perturbations by `full_movable`.

## What survives the exchanges

[Parallel links](../../TDCSG/Tensor/StripLabelsMenu.lean) have identical
displacements within each exchanged pair. A permissible split therefore
selects matching endpoint labels. Undoing the exchanges preserves the
cut. Conversely, whenever a row agrees within these pairs, its strict
witness selects both positive endpoints together or neither at each
exchange. This proves `relabel_menu`, including cuts that leave some
sites on the boundary. An odd row splits a consecutive pair, giving
`paired_menu`.

The [rank formula](cut-synthesis-rank.md) is $4^{D_r}$ for Hamming
distance $D_r$. Successive even prefixes give
$D_{2i+2}-D_{2i}=2-2a_i$ for pair weight $a_i$. An untouched pair also
has the intermediate prefix, revealing its order. Conversely every
allowed distance depends only on these data. All combinations occur
independently by [record_iff and classes](../../TDCSG/Tensor/StripLabelsRank.lean).
For comparison [Lu and Ye](https://arxiv.org/abs/2012.00396)
relate double resolution of hypercubes to coin weighing. Here the
available probes are constrained and each distance is absolute.

Among prefix lengths $0,\ldots,m-1$ exactly $d$ are missing. The
others suffice since complementing a word replaces $D$ by $m-D$.
If $q$ reads predict all ranks, undo the exchanges and adjoin those
$d$ missing prefixes. This resolves all terms on the ordinary strip,
so $q+d\ge m$ by the [width lower bound](rank-qutrit.md).
See [extract_iff](../../TDCSG/Tensor/StripLabelsCost.lean).

[Parity rigidity](pattern-rigidity.md) forces the support of an optimal
encoder to be a full parity of complementary pairs. The missing last
row excludes odd parity, so the support equals the entire paired menu.
Thus the very same complex amplitudes and recovery maps work for every
choice of exchanges. Exactly the known erasures of size at most one
are correctable. The raised strip also permits the odd parity.
See [strip_support, optimal_iff, optimal_losses and extra_code](../../TDCSG/Tensor/StripLabels.lean).

## Checks and limits

At width four the [public checks](../../scripts/tensor/StripLabels.lean)
give sixteen, twelve and nine profiles with zero, one and two
exchanges. The terms $1000$ and $0100$ collide after both exchanges.
The columns pairing $0000$ with $1111$ and $1100$ with $0011$ work
throughout. The erasure acts on the binary word register. Coherent
preparation and physical removal of lattice points are separate issues.

`StripLabelsCheck.robust` proves that each exchanged pair away from
the last stays indistinguishable on an open neighborhood. Three strict
determinant signs exclude opposing selections of the two links at
each occurrence. They vanish for the final horizontal links. A next
test is whether perturbing just those links reveals the order in
the last pair while the other pairs still reveal only their weights.

The focused build of `TDCSG.Tensor.StripLabels` passed. On the public
import all 36 axiom checks yielded only `propext`, `Classical.choice`
and `Quot.sound`.

    env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true scripts/tensor/StripLabels.lean
