# Independent review of hidden table labels and repeated edges

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**The degree, vertex and coloured query thresholds pass review.**
The [anonymous graph](physics-anonymous-graph.md) and
[repeated edge](physics-fixed-edge.md) proofs, the
[synthesis](opening-synthesis.md#one-permutation-on-both-matrix-axes)
and [physics §§7.17–18](../physics.md#717-which-averaging-schemes-preserve-the-signal)
agree on the experiment. Compare $C_7^2$ minus $C_{49}$, with the same
positive replica count $h$. Keep one rational mixture $(a,b,c)$ on every
factor. Simultaneous permutation of both axes hides the state labels.

## Independent checks

I inspected and replayed all ten Lean files before reading the articles.
Fresh examples through the two public modules and through
`import TDCSG.Physics` used $h=2$ and an equivalence constructed from
`state_card`. Axiom checks on all 51 public theorems, the examples and
both scripts reported only `propext`, `Classical.choice` and `Quot.sound`.

1. [AnonymousGraph.distinct_iff and polynomial_iff](../../TDCSG/Physics/AnonymousGraph.lean).
   With $(2,3,4)$ eight vertices fail at every budget and nine succeed
   at degree 16. Invariant polynomials fail at 15 and succeed at 16.
   For $(2,3,-5)$ both tests fail at 16 and succeed at 17. With
   $(2,0,4)$ every invariant polynomial ties. A state includes its
   replica. Identifying equal states retains every loop and repeated
   factor. The raw sum difference survives discarding collisions on
   nine vertices because all proper quotients tie. This conclusion
   concerns differences. Individual sums can change.
2. [FixedEdge.rigidity and double_eq](../../TDCSG/Physics/FixedEdge.lean).
   I checked the 36 normalized frames independently of the potential
   certificates. In a separate Lean evaluation I formed 16 equations in
   the nine row and nine column coordinates, equating the chosen row,
   column or column minus row along each edge. Eliminate unit pivots
   modulo 49, then divide the residual matrix by seven and take its
   rank modulo seven. With $r$ pivots and residual rank $t$, the two
   normalized readings are $49^{16-r}$ and $49^{16-r}/7^t$. Each residual
   pivot imposes one mod-seven constraint on a free cyclic coordinate.
   The original frame gave $(49,7)$, 31 other frames gave $(1,1)$ and
   four gave $(49,49)$. This computation checks the counts. The
   [kernel certificates](../../TDCSG/Physics/FixedEdgeCertificate.lean)
   prove the exclusions.

   Summing over six global permutations gives $84(abc)^5(a+b+c)$.
   After repetition the factor is $4116(abc)^5$ times $a^2+b^2+c^2$
   for the six original column edges, or $ab+bc+ca$ for the other ten.
   At $(3,6,-2)$ I checked zero on `Sum.inr (0,1)` and a nonzero gap
   on `Sum.inr (2,2)`. At $(2,3,-5)$ every position worked.
   Universality requires $abc\ne0$. Even a nonzero vector such as
   $(1,-1,0)$ fails everywhere.
3. [AnonymousGraph.transcript_eq and probability_gap](../../TDCSG/Physics/AnonymousGraphQuery.lean).
   I checked an arbitrary adaptive policy of length 15 and existence of
   a fixed list of 16 with different all-hit probabilities at hit value
   $1/98$. A proposed transcript fixes its branch. The same uniform
   permutation is used throughout. Exact mixed entries have a different
   answer alphabet. The affine indicator argument here uses a single
   chosen colour.

## A check on perfect identification

**Written argument.** Fix any deterministic adaptive policy of at most
$t$ coloured queries. Follow the branch answering $1/(49h)$ on loops
and zero elsewhere. This fixes the entire list of queries on that
branch. For each of its nonloop pairs, the two states under a uniform
permutation form a uniform ordered pair of distinct states. The
unconditional probability of a hit on either table is
$$
q=\frac{49h-1}{2401h-1}<\frac1{49}.
$$
The first departure from the branch requires a hit on one of those
fixed nonloop pairs. The union bound gives the specified transcript
probability at least $1-tq$ on each table, even for repeated pairs.
The total variation distance between transcript laws is one minus
their common mass, the sum of pointwise minima. This one transcript
therefore bounds the distance by $tq$. Through **49 queries** both
tables can produce it. A difference in law at 16 cannot give perfect
identification. The minimum for perfect identification remains
undetermined here.

The [tensor research questions](../planning/research-agents.md) correctly
separate weight recovery from table identification. A useful next
test for exact mixed queries is whether the same-cell term in a
response indicator can be collapsed while preserving free replica
choices. The polynomial degree bound alone does not settle this.

## Replay

```sh
export LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file
lake build TDCSG.Physics.AnonymousGraph TDCSG.Physics.FixedEdge
for source in TDCSG/Physics/AnonymousGraph*.lean TDCSG/Physics/FixedEdge*.lean
do
  lake env lean "$source" || exit 1
done
lake env lean scripts/physics/AnonymousGraph.lean
lake env lean scripts/physics/FixedEdge.lean
```
