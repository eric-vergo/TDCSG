# Sixteen entries with one averaged detector

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Sixteen entries are necessary and sufficient to distinguish the tables
of $C_{49}$ and $C_7\times C_7$.** This holds even when the only matrix
available is $Q=(P_R+P_C+P_D)/3$. The average is taken before multiplying
entries. In fact every positive rational weighting works on the same
sixteen-edge graph. With a colour missing, every graph ties.

[The graph model](../../TDCSG/Physics/TorsionGraphReadout.lean)
sums over one microscopic index at each vertex. Indices may coincide.
Every occurrence of a vertex uses the same cell and replica. Loops,
parallel edges and isolated vertices are allowed. For $v$ vertices,
$e$ edges, state set $X$ and edge colours $k_j$, the reading is
$$
|X|^{e-v}\sum_{q:V\to X}\prod_{j\in E}
  P_{k_j}(q(u_j),q(v_j)).
$$
Both models have the same positive replication. Cost is the number of
matrix factors in this moment. Evaluating the full sum can involve many
more than sixteen individual matrix lookups.

## Why the counts differ

All declarations below are in `TDCSG.Physics.TorsionGraph`.
In each colour, identify the endpoints of every edge. Assign one label
to each resulting component, including singleton components. At a vertex
the labels are row $r$, negated column $-c$ and difference $-r+c$.
For abelian groups they sum to zero. The equivalence `solutions` gives
exactly these equations and one free replica per vertex. Theorem
`contraction_eq` supplies their common scalar factor.
[Cavenagh and Wanless](https://arxiv.org/abs/0807.2707) use related
three-term presentations for two-coloured triangulations. Here the
component partitions are arbitrary.

For $n>0$ write $K_n$ for the solutions modulo $n$ and $L_n$ for vertex
weights summing to zero on every component modulo $n$. With $b$ components
across all three colours,
[dual_count](../../TDCSG/Physics/TorsionGraphDual.lean) gives
$$
|K_n|n^v=|L_n|n^b.
$$
Pair the vertex equations with the weights and sum the standard additive
character over labels and weights. Summing over weights first detects
the equations. Summing over labels first detects zero component sums.

For any positive integer $p$, reduction $L_{p^2}\to L_p$ has kernel
isomorphic to $L_p$ by multiplication by $p$.
[The lifting criterion](../../TDCSG/Physics/TorsionGraphLift.lean)
`count_iff` and the dual identity give `contraction_le` and
`contraction_iff`. The cyclic reading is at most the product reading,
with equality exactly when all relations lift modulo $p^2$. The product
count uses two independent copies of $K_p$. A missed relation has no
integral lift. The converse requires care. For the single equation with
coefficient $p^2$, the weight one lifts modulo $p^2$ but has no integral
lift for $p>1$.

## Charging the support

[The support proof](../../TDCSG/Physics/TorsionGraphSupport.lean)
keeps vertices whose weights are nonzero modulo $p$. Intersect the
original components with this support and drop empty blocks. An integral
lift there would extend by zero. Paths can run through discarded vertices.

For one colour with $e_k$ edges and $b_k$ surviving blocks, put an arbitrary
bit on each of the $s$ supported vertices and zero elsewhere. Record one
bit per surviving block at a chosen supported vertex, plus the difference
modulo two across each original edge of this colour. Equal records imply
that the two assignments differ by a constant on each component, zero at
the chosen vertex. Thus `forest` gives $2^s\le 2^{e_k+b_k}$.
Summing the three inequalities on exponents proves the forest budget.

[The cost theorems](../../TDCSG/Physics/TorsionGraphCost.lean)
`support` and `transfer` pass this obstruction to the
[paired-minor bounds](physics-doubling-tensor.md). For prime $p$,
`cost` and `cost_pow` give some $r$ with
$$
p\le\binom r{\lfloor r/2\rfloor},\qquad 3r\le e,\qquad
3r+2\le 2v,\qquad p\le 2^{\lfloor e/3\rfloor}.
$$
At seven, `sixteen` applies `DoublingMinor.sixteen` to exclude fifteen
entries too. The theorem `sharp` gives readings 7 and 49 on the nine
vertices of the closed doubling chain $1,2,4,8$.

## Forgetting colours

[The mixed detector](../../TDCSG/Physics/TorsionGraph.lean)
uses the same coefficients $w_k$ on both tables. Theorem `read_blend`
expands its moment into a sum over colourings, with weight
$\prod_j w_{k_j}$. By `blend_sixteen`, even signed rational coefficients
require sixteen entries. For positive weights all coloured gaps have the
same sign, so any strict gap survives by `blend_gap_iff`. Forgetting the
doubling graph's colours gives `blend_sharp`.

[The boundary case](../../TDCSG/Physics/TorsionGraphPair.lean)
`pair_equiv` applies to any two equal-order finite groups. Any two labels
and the replica specify a state uniquely. Transport both labels by a
bijection of the underlying sets, preserving each equality. This matches
the entire weighted matrices when a third coefficient vanishes.
Consequently `wiring_iff` gives the exact criterion on the nonnegative
weights. For memory readout, this offers a test for averaging measurements
before a shared-index product. Check for a common sign of the differences
at every assignment of measurement types to the factors.

For [signed weights](physics-torsion-signed.md) the sum of the three
coefficients matters. If they are all nonzero and their sum vanishes,
every sixteen-factor graph ties. Repeating one edge of the doubling
graph distinguishes the tables. The same edge works for every such
choice of coefficients and positive replica count.

## Replay

The [checks](../../scripts/physics/TorsionGraph.lean) include a path through an
omitted vertex, repeated edges, a loop, a nonzero lift, uniform averaging,
a missing colour and the order-121 lower bound of eighteen entries.
Whether eighteen through twenty-one entries can distinguish the order-121
pair remains open here. The known construction costs twenty-two.

```sh
export LEAN_NUM_THREADS=2
lake build TDCSG.Physics.TorsionGraphPair
lake env lean scripts/physics/TorsionGraph.lean
```
