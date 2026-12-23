# Independent review of shared labels, hidden routes and real readings

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The three results at `972b927` pass review. I inspected the definitions,
hypotheses and proofs, rebuilt the library and ran fresh checks through
`import TDCSG` before reading the three scripts and comparing the articles
and synthesis. The two signed-weight arguments below are written extensions.

## Independent Lean checks

1. **Shared labels.** In [the graph model](physics-torsion-graph.md),
   a difference loop on one vertex plus an isolated vertex gives 3 for
   $C_3$ with two replicas. This checks the negative normalization exponent.
   On $0\to1\leftarrow2$, the row component still identifies 0 and 2
   when only these endpoints survive. [The lifting test](../../TDCSG/Physics/TorsionGraphReadout.lean)
   `contraction_iff` and `sharp` imply that reduction misses a relation
   for the doubling graph. Empty replication gives zero on its cyclic
   side. With two replicas, weights $(1/2,1/3,1/6)$ separate the tables,
   as do $(-1,-1,-1)$ by even degree. Weights $(-3,2,0)$ tie.
   Each vertex uses one shared microscopic index, with coincidences
   allowed. Cost counts factors in the summed moment.
2. **Hidden route.** The [reference marginal](../../TDCSG/Physics/ReflectionCostCell.lean)
   uses the transpose of $V^*JV$. For columns $e_0,i e_8$ the untransposed
   entry $(0,1)$ is $i$, while the fair marginal entry $((0,0),(1,1))$
   is $-i/4$. I also expanded the partial trace directly, without
   `erased_entries`. For columns $e_2,e_4,i e_6$ and $p=1/5$, entry
   $((0,0),(1,2))$ is $-2i/15$. The trace norm of $\mathrm{diag}(1,-1)$
   is 2. At $K=6$ a fair route costs $1/3$ on the attaining code and
   no isometry attains zero. At $p=1$, $K=9$ costs zero.
   [The minimum](physics-reflection-cost.md) compares the maximally
   entangled input's erased marginal with $\sigma\otimes I_K/K$ on this
   cell. Extending it to the full crop requires controlling mass outside
   the cell. The unitary measurement bound `sum_abs_diag_le` also applies
   to testing two cuts of one encoder.
3. **Half-weight readings.** I evaluated the principal characters at
   levels 1, 2 and 4 by `period_kernel`, obtaining $1,2/3,2/3$.
   The first pair attains [the norm bound](holonomy-reading-norm.md)
   with minimal polynomial degree one. The second shows why unequal
   readings are required. For arbitrary characters at levels 8 and 15,
   `reading_gap_minpoly` gives $8355585^{-d}$ for unequal readings.
   The script verifies degree two for the level-eleven fifth-root
   difference. The proof of `period_numerator` treats level one separately.
   Extending embeddings from the field of the difference justifies using
   its degree. A next test is to find a close pair with degree strictly
   below that of its joint real digits. The bound alone cannot classify ties.

## Signed weights at sixteen entries, in writing

Use the same rational weights $w=(a,b,c)$ for row, column and difference
on every edge of both models, with a common positive replica count $h$.
Signed weights define a linear combination of projections. Write
$\Delta_G(w)$ for the normalized [blended reading](../../TDCSG/Physics/TorsionGraph.lean)
on $C_7^2$ **minus** that on $C_{49}$. For every sixteen-edge graph,
$$
\Delta_G(w)=B_G(abc)^5(a+b+c),\qquad B_G=\Delta_G(1,1,1)/3.
$$

Indeed, in the expansion `read_blend`, a colouring contributing a nonzero
gap supplies a supported obstruction by [support](../../TDCSG/Physics/TorsionGraphCost.lean).
Put the largest partition last and apply [seven_cost](../../TDCSG/Physics/DoublingMinorSupport.lean).
The support size $s$ is at least nine. Every surviving block contains at
least two vertices since a singleton cannot balance a nonzero weight.
For each colour with $b_k$ surviving blocks, [forest](../../TDCSG/Physics/TorsionGraphSupport.lean)
gives $e_k\ge s-b_k\ge s/2$. The three counts therefore permute $(5,5,6)$.
Permuting colours preserves the coloured contraction since the three
component variables in `solutions` enter symmetrically after negating the
column. The three monomials have equal coefficients. Evaluating at all
ones gives the formula. On the doubling wiring, $B_G>0$ by `contraction_le`
and `sharp`.

## A seventeenth entry for zero-sum weights, in writing

Suppose $abc\ne0$ and $a+b+c=0$. For each edge $j$ of the doubling
wiring $G$, form $G_j$ by duplicating that edge. Put $n=49$, $m=nh$,
$x=n^2h$ and $S=a^2+b^2+c^2$. Pointwise, with $Q_w$ the blended detector,
$$
Q_w^2=m^{-1}Q_{(a^2,b^2,c^2)}
 +m^{-2}\big((a+b+c)^2-S\big)\,\mathbf1_{\text{same cell}}.
$$
Two matching labels force the same cell. The replica coordinates stay
independent. With distinct endpoints the indicator term identifies the
vertices in the remaining fifteen factors. Relative to that merged
graph's normalization the multiplier apart from the weight polynomial
is $xh/m^2=1$. For a loop the indicator is automatic and the corresponding
multiplier is $x^2/m^2=n^2$. Both fifteen-factor gaps vanish by
`blend_sixteen`, including for loops and repeated edges.

The first term replaces the weights on edge $j$ by their squares, with
normalization factor $x/m=n$. Sum over the sixteen choices of $j$.
A colouring of counts $(6,5,5)$ acquires the multiplier
$6a+5b+5c=a$, apart from $n$. The two other permutations give $b,c$.
Thus
$$
\sum_j\Delta_{G_j}(w)=n B_G(abc)^5 S\ne0.
$$
One fixed duplicate works for all these triples. Group the contributing
colourings by the six permutations of their colours. For fixed $j$,
factor out $n(abc)^5$ and the common coloured gap on each orbit. If
$j$ carries the colour used six times, the remaining sum is $2S$.
Otherwise the six terms are the ordered products of distinct indexed
weights, summing to $(a+b+c)^2-S=-S$. Thus each duplicate has gap a
constant times $(abc)^5 S$, and the displayed sum forces some constant
to be nonzero. Finding an explicit edge is a further test.

This gives minimum seventeen for
$(1,1,-2)$ and every such zero-sum triple. With $abc(a+b+c)\ne0$
the minimum is sixteen. If $abc=0$, [missing](../../TDCSG/Physics/TorsionGraphPair.lean)
gives a tie on every graph.

I checked the pointwise square identity and the polynomial arithmetic
in temporary Lean examples. The graph arguments here still require
formalization, especially the normalization after merging two vertices.

## Replay

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG
lake env lean scripts/physics/TorsionGraph.lean
lake env lean scripts/physics/ReflectionCost.lean
lake env lean scripts/continuation/ReadingNorm.lean
```

The build and all three scripts succeeded. My 20 public axiom checks
and the scripts' 40 checks listed only `propext`, `Classical.choice`
and `Quot.sound`. This review did not repeat a full kernel replay or
regenerate the 191-row crop.
