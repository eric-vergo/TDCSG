# Tensor contractions for third, fifth and seventh roots

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

How many entries of the [three table projections](physics-tetrahedron.md)
separate $C_{p^2}$ from $C_p^2$? All their word traces agree. The answer
depends on whether different vertices may use the same microscopic state.

| $p$ | Ordinary minimum | Maximum degree three | Injective, even at degree one | Ordinary minimizing vertices, ignoring isolates |
| --- | ---: | ---: | ---: | ---: |
| 2 | 6 | 6 | 6 | 4 |
| 3 | 10 | 12 | 10 | 6 |
| 5 | 14 | 18 | 14 | 8 |

The degree-three bound allows repetitions. All counts use ordered
assignments. Lean proves the two contractions, the lifting test at
three and the [reduction to supported relations](physics-torsion-graph.md).
The shape classification, prime-five lower bound and injective
comparison below are written arguments.
The [replay](../../scripts/physics/HexagonTensor.lean) checks both shape classifications
independently by finite enumeration.

## A sixteen-entry upper bound at seven

[`TorsionCost.seven_eq`](../../TDCSG/Physics/TorsionCost.lean) counts the elements
with $7d=0$ in any finite additive group, with any positive replication.
The three diagonal cells share a difference. Three more cells share
an anchor row. Pair each of these with a cell whose row displacement
is $d$, $2d$ or $4d$, respectively, and whose column is the next one
in cyclic order. Equality of differences doubles the displacement on
each step. Closing the cycle forces $8d=d$. Conversely the two anchor
coordinates and any such $d$ determine all nine cells. The row, column
and difference constraints need five, six and five edges respectively.

The normalized contraction gives **7** on $C_{49}$ and **49** on
$C_7^2$ by `seven_separation`. The [sixteen-entry lower bound](../../TDCSG/Physics/TorsionGraphCost.lean)
applies to every coloured graph with ordinary assignments.

## What to measure

For a finite group of order $n$ use states $(r,c,u)$, with $h>0$ choices
of replica $u$. The labels are $R=r$, $C=c$ and $D=-r+c$. An edge of
colour $i$ contributes $1/(nh)$ for equal $i$ labels and zero otherwise.
Sum products over vertex assignments and multiply by $m^{E-V}$ for
$m=n^2h$, $E$ edges and $V$ vertices. The result is the valid **cell**
count times $n^{E-2V}$. All $h^V$ choices remain available even when cells
coincide. In each row of the next table join each indicated block by a tree.

| Test | Row blocks | Column blocks | Difference blocks |
| --- | --- | --- | --- |
| Hexagon | 12, 34, 50 | 01, 23, 45 | 024, 135 |
| Ladder | 014, 25, 367 | 023, 16, 457 | 06, 17, 24, 35 |

[Hexagon](../../TDCSG/Physics/HexagonTensor.lean) `contraction_eq` and
[ladder](../../TDCSG/Physics/HexagonTensorFive.lean) `ladder_eq` give
$|\{t:pt=0\}|$ for **any** finite group, in additive notation.
The answers are $3,9$ and $5,25$ at every positive replication.
Replacing each triple by a star with a fresh centre gives the same scalar
by `cubic_eq` and `cubicLadder_eq`.

For the hexagon, using only $Q=(P_R+P_C+P_D)/3$ still works. Expand
each entry separately. Among $3^{10}$ colourings the replay finds six
separating ones when the two path centres are adjacent on the cycle and
24 when opposite. Each contributes $243$ versus $729$ cells. Thus the
normalized gaps are $36/3^{10}$ and $144/3^{10}$.

## Why smaller graphs tie

For abelian tables give each monochromatic component one variable,
including isolated vertices in every colour. Negate the column variables.
The cell count is the kernel size of the matrix $M$ with one equation per
vertex summing its three variables. This presentation is related to
[Cavenagh and Wanless on Latin trades](https://arxiv.org/abs/0807.2707).
Here arbitrary partitions and coincident values are allowed. Negating the
column variables makes all three colours interchangeable.

A gap occurs exactly when some mod-$p$ relation between rows fails to
lift modulo $p^2$. Indeed, pivot on units modulo $p^2$ to reduce the matrix
to an identity and a residual $pB$. If $r$ pivots were used on $d$ columns,
the counts are $p^{2(d-r)-\operatorname{rank}_{\mathbb F_p}B}$ and
$p^{2(d-r)}$. The residual also obstructs lifting some left relation
exactly when $B$ is nonzero modulo $p$.

Restrict each component to the support of such a relation and discard
empty blocks. A lift there would extend by zero. Every block has size at
least two, since the coefficients sum to zero on it. For $k$ supported
vertices and $b$ blocks across the three partitions, joining the blocks
costs at least
$$
 f=3k-b\ \ge\ 3\lceil k/2\rceil
$$
edges, even via extra vertices. Trees on the support attain this cost
and still distinguish. Hence at a minimum the trees exhaust the graph
apart from isolates. Two supported vertices cannot share two blocks.
Otherwise those two trees can each include their common edge, forcing
the two cells equal. Merging them saves two edges and preserves the cell
count. Thus any two partitions place the support in distinct grid cells.

**Three.** [Relation.lift](../../TDCSG/Physics/HexagonTensorLift.lean)
gives an integral lift if $f\le9$ or $3f-3k\le11$. The theorem `sharp`
exhibits failure at both next values. At ten edges `lift_small` leaves
only $k=6$. At least two partitions are perfect matchings. They have no
common edge, so form a single alternating hexagon. The coefficients
alternate around it. A remaining block obstructs only with signed
excess $\pm3$, giving precisely the two parity triples.

**Five.** Through fourteen edges $k\le8$. At $k\le5$ only $k=4$ can
fit in every two-partition grid, and then all blocks are pairs. At six
points at least two partitions are perfect matchings by the grid bound.
At eight points the same holds unless the block counts are $4,3,3$.
Two matchings give alternating cycles of lengths at least four. A
cycle of length $2l$ contributes one variable with alternating signs to
the remaining equations. Its column of signed excesses is a sum of $l$
differences of coordinate vectors, by pairing the two parities.
Every minor of a matrix of such differences is $0,1$ or $-1$ by expansion
along a sparse column or zero column sums. By multilinearity, minors
here have absolute value at most four (one cycle or two squares).
Thus all mod-five solutions lift, by pivoting on a maximal nonzero minor.

At seven points each partition must have sizes $3,2,2$ by the grid
bound. After enforcing all pairs, the three triples impose just the
same total-sum equation. Each connected component of the pair graph
is bipartite since the relation is nonzero everywhere. Its coefficient
is the imbalance of the two sides. In a nontrivial component the larger
side is at most three times the smaller by the degree bound, so the
imbalance is less than five. An isolated vertex contributes one.
Again every solution lifts.

This leaves eight points with counts $4,3,3$, already costing fourteen.
The two three-block partitions form a grid with rows $A,B,C$, columns
$X,Y,Z$ and just $BY$ missing. The matching cannot pair cells in a common
line. Consider the four corners on rows $A,C$ and columns $X,Z$.

* Two corner-to-corner pairs force $A=C$ and $X=Z$ since doubling is
  invertible. The remaining pairs then impose one identical equation.
* With one such pair, symmetry gives $AX$ paired with $CZ$, $AZ$ with
  $CY$, $CX$ with $BZ$ and $AY$ with $BX$. Then $t=C-A=Z-X=Y-Z=B-C$
  and $B-A=X-Y$, so $4t=0$. Both tables force $t=0$.
* Otherwise the two corners paired with $AY,CY$ occupy opposite rows.
  The two others must occupy opposite columns to pair with $BX,BZ$.
  Thus each pair of corners is a diagonal and the matching is forced
  up to symmetry. This is the ladder.

**Degree three.** Each supported vertex needs all three colours, so
it is a leaf in each colour. Connecting $j$ leaves costs at least
$2j-3$ edges by the degree sum in a spanning tree. This gives the second
budget $3f-3k$. At five, $f\ge14$ suffices for $k\le8$.
For $k=9$ or $k\ge11$, use $f\ge3\lceil k/2\rceil$.
At ten points $f=15$ would give only pairs, which lift by alternating
signs, so $f\ge16$. All cases cost at least eighteen.

**Injective assignments.** Use inclusion-exclusion on equal microscopic
indices before extracting replica factors. Each term is an ordinary
quotient graph with the original edge count, so smaller graphs still tie.
At the minimum, split every vertex into separate edge endpoints to make
a matching. Identifying endpoints recovers the original witness. Every
separating quotient has the same number of vertices by the classification
above and the [six-edge result](physics-tetrahedron.md). There can be no
isolates because every endpoint is used and loops waste an edge. Hence
all separating terms have the same sign, since each block of size $j$
contributes $(-1)^{j-1}(j-1)!$ and all ordinary gaps have one sign.
This proves the degree-one claim.

## Replay and next test

The script sorts nonzero coefficients up to common scaling, enumerates
unordered triples of partitions with zero block sums modulo $p$, and
tests the linear equations for corrections modulo $p^2$. Among 308 and
110,494 cases it finds respectively six and sixteen nonlifting cases,
all of the stated shapes. Separately it uses the actual edge equations
on cells for both exhaustive colouring counts.

```sh
lake build TDCSG.Physics.HexagonTensorFive TDCSG.Physics.HexagonTensorLift
lake env lean --run scripts/physics/HexagonTensor.lean --check
```

For a written extension choose $a,b\ge1$. Link $a$ successive column
steps by pairing $(R_0,C_i)$ with $(R_1,C_{i+1})$ in the difference
colour. Each step adds $t=R_1-R_0$ on the left. From $R_1$ take
$b$ row steps back to $R_0$, each pairing the current row at $C_0$
with the next at $C_a$. These steps add $at$ on the left.
Closure gives $(ab+1)t=0$ with just the two anchor labels free.
The $2(a+b)$ vertices need $4(a+b)-2$ edges. At seven this costs
eighteen entries for $a=2,b=3$. The [doubling chain](physics-doubling-tensor.md)
attains the minimum of sixteen. The least cost at seven with at most
three edges incident to each vertex remains a separate question.
