# Which doubling edge can be repeated?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**If all three weights are nonzero and their sum vanishes, repeat any
of the sixteen edges.** For one choice that works with nonzero weights
regardless of their sum, repeat a column edge. For example, use
`Sum.inr (1, 0)`. These claims concern the
[nine-vertex doubling graph](physics-doubling-tensor.md) at order 49.

Write $\Delta$ for the normalized product-table reading on $C_7^2$ minus
the cyclic reading on $C_{49}$. The same rational mixture of the row,
column and difference projections occurs at every edge, including the
duplicate. Each vertex shares one microscopic state among its entries.
Allow coincidences and any common positive replica count.

## The two classes

For weights $(a,b,c)$ let $S=a^2+b^2+c^2$ and $P=ab+bc+ca$.
[FixedEdge.lean](../../TDCSG/Physics/FixedEdge.lean) gives
$\Delta=84(abc)^5(a+b+c)$ in `gap_eq`. For the seventeen-factor
graph repeating edge $j$, `double_eq` and `excess_eq` give

| Original edges | Count | Signed excess $D_j$ | $\Delta_j$ |
| --- | ---: | ---: | ---: |
| Column | 6 | 504 | $4116(abc)^5 S$ |
| Row or difference | 10 | $-252$ | $4116(abc)^5 P$ |

At step $i$ write $D_i=(0,i)$, $A_i=(1,i)$, $O_i=(2,i)$ for the
diagonal, anchor and output vertices. The six column edges are
`Sum.inr (1, i)` and `Sum.inr (2, i)` for
$i=0,1,2$. They join $D_i$ to $A_i$ and $D_{i+1}$ to $O_i$ respectively,
with indices modulo three. If $a+b+c=0$, then $P=-S/2$. Hence
`any_edge` attains the [sharp minimum](physics-torsion-signed.md) of
seventeen whenever $abc\ne0$. Allowing arbitrary totals, `universal_iff`
makes the column condition necessary as well as sufficient. For
$(2,2,-1)$ the original gap is $-258048$ and all ten noncolumn
duplicates give zero. A missing weight always gives a tie.

## Why only six colourings contribute

1. [Full support](../../TDCSG/Physics/FixedEdgeSupport.lean).
   A nonzero coloured gap gives a mod-seven obstruction on a subset
   of vertices. Put the largest partition last and apply
   `DoublingMinor.seven_cost`. The support needs at least nine vertices,
   hence all nine. A potential on a colour is a function constant across
   every edge of that colour. Its pairing with the obstruction is zero
   because each component sum vanishes modulo seven. A sum of three
   potentials therefore cannot equal a single vertex indicator
   (`no_point`). In particular every vertex sees every colour.
2. [Triangles](../../TDCSG/Physics/FixedEdgePattern.lean).
   The lifting criterion allows reducing to one replica.
   [Injective counting](physics-anonymous-graph.md) then gives a
   compatible assignment of distinct cells on at least one table.
   Two edges of the same colour in a triangle propagate one equality to
   the remaining edge. If its colour is different, its endpoints agree in
   two labels and coincide. At a degree-three vertex all incident colours
   differ. So each triangle containing such a vertex uses all three.
3. Write $x_i,y_i,z_i$ for the colours on $D_iO_i,D_iA_i,A_iO_i$.
   Degree three at $O_i$ forces $y_i$ on $D_{i+1}O_i$. At $A_1,A_2$ it
   forces $x_1,x_2$ on the anchor stars. The two triangles through
   $O_0,O_2$ force $z_0,z_2$ on $D_0D_1,D_0D_2$. All sixteen edges are
   determined. [Permuting the colours](../../TDCSG/Physics/FixedEdgeColour.lean)
   preserves the coefficient by cycling labels and transposing cells.
   Fix the first triple in the original order, leaving $6^2$ cases.
4. [Certificates](../../TDCSG/Physics/FixedEdgeCertificate.lean).
   For each of the 35 other cases Lean checks a sum of three potentials
   equal to a vertex indicator. Each numeral stores the vertex index,
   then nine digits per colour in base nine, least significant first.
   The kernel checks the sixteen endpoint equalities and nine values
   modulo seven directly. Thus `rigidity` forces one global permutation.

The surviving colourings each give $49-7=42$ by `TorsionGraph.sharp`,
so the all-ones gap is 252. Their weights are $(abc)^5$ times the weight
of the sixfold colour. Marking $j$ multiplies this by its own colour
weight. Summing those two factors over all permutations yields $2S$ if
the original edge was column and $2P$ otherwise. The
[entry-square formula](../../TDCSG/Physics/TorsionSignedDouble.lean)
contributes the factor 49, giving $49\cdot42\cdot2=4116$.

## What the comparison retains

For $abc\ne0$, two repeated-edge gaps agree exactly when the
positions belong to the same class or the weights are all equal.
The [script](../../scripts/physics/FixedEdge.lean) proves `same_gap_iff` using
$2(S-P)=(a-b)^2+(b-c)^2+(c-a)^2$. It also checks `positions`,
`obstruction` and the distinct-state version at zero total.

A global change of labels preserves every coloured coefficient.
Changing a single local triangle frame in the normalized pattern kills
the coefficient. Compare the global choice of conjugation in
[odd-order character readings](holonomy-odd-trace.md) and the local
change of a hidden route in [survivor packing](physics-single-swap.md).
Here summing over colourings leaves just the two edge classes. For a
different problem about groups and partial Latin squares,
[Wanless and Webb](https://arxiv.org/abs/1504.08101) classify smallest
patterns excluded from every group table of given order. The present
test compares weighted counts on two specified tables. Rigidity for
other sixteen-edge wirings remains a separate question.

```sh
export LEAN_NUM_THREADS=2
lake build TDCSG.Physics.FixedEdge
lake env lean scripts/physics/FixedEdge.lean
```
