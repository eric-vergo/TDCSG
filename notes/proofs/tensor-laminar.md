# One expensive tensor in a sum

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol

The [many-site question](tensor-cuts.md#research-target-for-different-wire-profiles)
allows a different source for every summand. For ordinary norm error,
one summand suffices on **all disjoint or nested cuts at once**. Two
crossing cuts can already defeat this conclusion for an exact binary
shared target. Both statements are proved in Lean. The geometric
uncrossing results below are written proofs.

## A simultaneous inequality in Lean

Use finite complex coefficient arrays and the squared Frobenius norm
$M(Y)=\sum_x |Y_x|^2$. For each oriented cut $S$, write $Y_S$ for
the matrix with rows on $S$ and take $b_S$ with
$\|Y_S^* v\|^2\le b_S$ for every unit vector $v$. A family is
laminar when any two sets are disjoint or one contains the other.
Choose any one set $S_j$ in that family per term. The
[assigned bound](../../TDCSG/Tensor/LaminarEstimate.lean) is

$$
 M(Y) \le M\Big(Y-\sum_j T_j\Big)
       +\sum_j b_{S_j}\,\operatorname{rank} (T_j)_{S_j}.
$$

1. Choose a smallest assigned set $S$. Let $Q$ project onto the column
   space of its term $T$ in this flattening, and write $X$ for the rest
   of the sum. The new residual is
   $Y-(I-Q)X=QY+(I-Q)(Y-X-T)$. The two components are orthogonal.
   The increase in squared error is at most $M(QY)\le b_S\operatorname{rank}T_S$
   by summing over an orthonormal basis of the range of $Q$.
   [Projection proof](../../TDCSG/Tensor/LaminarProjection.lean)
2. Apply $I-Q$ to every remaining term. On each later cut the operation
   is on one side, so it cannot increase that term's assigned rank.
   [Matrix factorization](../../TDCSG/Tensor/LaminarAction.lean)
   Induct on the remaining terms, always using the original target.
   This proof places no condition on cancellation or individual norms.

For a shared target with nonempty alphabets, let $D_S$ be its cut rank.
With $a,b$ internal assignments on the two sides and $D_S$ crossing
assignments, there are $D_S$ disjoint all-ones rectangles of size
$a\times b$, with zero padding. Here $M(Y)=abD_S$. Cauchy–Schwarz on
the $a$ rows in each rectangle gives $b_S=ab=M(Y)/D_S$.
[Shared marginal proof](../../TDCSG/Tensor/LaminarShared.lean)

For a nonempty finite family of cuts, choose a minimizing cut for
each term. With $m\ge1$ terms and relative norm error $\epsilon<1$,

$$
 \sum_j\min_S\frac{\operatorname{rank}(T_j)_S}{D_S}
 \ge 1-\epsilon^2.
$$

Thus one term has every ratio at least $(1-\epsilon^2)/m$.
[Example](../../TDCSG/Tensor/LaminarExamples.lean) `three_ranks` gives
rank at least five simultaneously on all three singleton cuts for two
terms approximating an 11-valued diagonal with relative error at most
one half.

## Tree prices in Lean

Orient each edge of a finite weighted tree away from a root and use
the sites beyond it as the cut. These sets are laminar. Each shared
label pays the sum of weights splitting its support times its binary
log alphabet size. This is the weight of its spanning subtree per bit.
For a wire it is just the tree distance per bit. Let $W$ denote the
sum of these label prices and $L$ the sum of edge lengths.
[Price bound](../../TDCSG/Tensor/Laminar.lean) `price_bound` proves
that if $T_j$ is a [site restriction](../../TDCSG/Tensor/SharedRestriction.lean)
of a shared source $B_j$, then for some $j$

$$
 W(Y)\le W(B_j)+L\log_2\frac{m}{1-\epsilon^2}.
$$

The formal input is any nonnegative weighted laminar cut family. Each
source may have different occurrences, alphabets, multiplicities and
local maps. The proof uses rank monotonicity for this same $j$ on
each cut before taking logarithms. For collinear sites use nested
prefixes weighted by consecutive gaps. At three sites `price_bound_three`
uses singleton weights $(d_{ij}+d_{ik}-d_{jk})/2$. The checked identities
`arm_add` and `arm_sum` give each pair distance and the triangle's
half-perimeter respectively, including degeneracies.

## Why crossing cuts fail in Lean

For binary $i,j,k,l$ let $e_{01}=1$, $e_{10}=-1$, $e_{00}=e_{11}=0$.
The [exact example](../../TDCSG/Tensor/LaminarCrossing.lean) proves

$$
 \delta_{ij}\delta_{kl}=e_{ik}e_{jl}+\delta_{il}\delta_{jk}.
$$

The target has rank four on both $ik\mid jl$ and $il\mid jk$. Each
term has rank at most one on its respective cut by outer product
factorization. Thus the sum of minima is at most $1/2$ at zero error.
The alternating wire is an equality wire after a signed basis change
at one endpoint. Placing $i,k,j,l$ in cyclic order on a square makes
the target the diagonals and the two sources opposite sides. This
does not contradict a weighted price inequality with logarithmic loss.
Direct expansion of its $n$th power uses $2^n$ terms.

**Characterization for a fixed family of cuts (written).** On a finite
nonempty set of sites, simultaneous recovery for every shared target
and every finite nonempty sum with relative norm error below one holds
if and only if the underlying bipartitions are pairwise compatible.
Compatibility means that at least one of the four intersections of
the two sides is empty for each pair. In that case orient every split
away from a fixed root site. The two root sides intersect, so the
other sides are disjoint or nested. Changing orientation transposes
the flattening up to reindexing and preserves rank. The laminar bound
therefore applies. For the converse choose two incompatible cuts $S,T$
and place $i,j,k,l$ respectively in $S\cap T$, $S^c\cap T^c$,
$S\cap T^c$, $S^c\cap T$. Give every other site a singleton alphabet.
This padding preserves the two ranks of each tensor, so the binary
example violates recovery on the family. An empty family has no rank
requirements.

## Uncrossing and an exact polygon criterion (written)

We seek a tree whose pair distances are at most the corresponding
Euclidean distances. Write
$\Delta(H)$ for the half-perimeter of the convex hull of $H$, with
length for a segment and zero for a singleton or empty set.

Start with the [line-cut measure](../../TDCSG/Tensor/Cut.lean),
half the product of angle measure on $[0,\pi]$ and threshold length.
Group lines by their nontrivial split on the finite set of sites.
The weight separating a pair equals its distance by the
[segment formula](../../TDCSG/Tensor/CutWidth.lean). The weight
splitting any support $H$ equals $\Delta(H)$ by integration of its
projected span.

**One support, arbitrary finite planar sites.** Keep its split price
fixed and all pair distances bounded above by their original values.
Minimize the sum of all pair distances over nonnegative split weights.
A minimizer exists since each weight is bounded by a separated pair's
distance. Two incompatible positive splits have four nonempty cells
$A,B,C,D$ with splits $AB\mid CD$ and $BC\mid DA$. Remove an equal
positive weight from both and replace it by the same weight on each
of two splits isolating opposite cells. Isolating $A,C$ decreases
$B$–$D$ distances by twice that weight and preserves every other
distance. Isolating $B,D$ does the reverse. Both decrease the objective.

Either choice preserves a support meeting at most one cell, two
adjacent cells or all four. A support meeting two opposite cells
or three cells requires isolating the opposite pair it meets. Thus
one support always permits uncrossing. The minimizer has only
compatible splits. Orient them away from any fixed site. The resulting
laminar sets form a tree by linking each set to its smallest strict
superset, adjoining the whole set and missing singleton leaves at
zero cost. Contracting edges that do not split the support leaves total
length exactly $\Delta(H)$ without raising any pair distance.

**Several supports in strictly convex position.** Suppose the union
$V$ of the target supports consists of vertices of a strictly convex
polygon. Include each support's hull edges, with one edge for a pair.
There exists a tree with distances bounded by Euclidean distances
and all support prices equal to their half-perimeters **if and only
if no two of these edges cross properly**. Shared endpoints and
repeated edges are allowed.

* Sufficiency. Work on $V$, restricting the minimization to circular
  splits, whose sides are consecutive runs of vertices. Line cuts
  are circular. For two incompatible circular splits the four cells
  are consecutive runs in cyclic order, so both replacements remain
  circular. A demand forcing isolation of $A,C$ misses at least one
  of $B,D$, so two consecutive vertices of that demand span from
  $A$ to $C$ across the missing cell. This gives a hull edge.
  An opposite choice forced by another demand would give a crossing
  hull edge from $B$ to $D$. Thus one choice preserves every price.
  Include $V$ itself as a demand to keep total length $\Delta(V)$.
* Necessity. Traverse each support cyclically, doubling a segment.
  Every tree edge splitting that support is crossed at least twice.
  Twice its subtree length is at most the length of the tour in the
  tree, which is at most the Euclidean perimeter. Equality forces
  each hull edge distance to be saturated. Two crossing edges would
  then have a strictly greater sum than either other pairing of their
  endpoints, by splitting the diagonals at the crossing and applying
  strict triangle inequalities. In a tree the two largest pairing
  sums coincide. Indeed singleton splits contribute equally to all
  three and compatible two-against-two splits all give the same
  pairing. This direction allows arbitrary tree splits.

Additional sites outside $V$ can be placed in the same tree one at a
time. For a new site take closed balls around the placed sites with
radii their Euclidean distances to the new one. Any two meet by the
triangle inequality. Connected closed subtrees of a finite metric
tree have the finite intersection property for pairwise intersections.
Root the tree and choose the deepest of their nearest points to the
root. On a path to a point of intersection with any other subtree,
both nearest points occur in depth order, so the deepest lies in both.
Place the new site there, subdividing an edge if needed. Distinct
Euclidean sites may occupy the same point of this tree.

The convex-position hypothesis matters. Take all six pair demands on
$(0,0),(4,0),(0,3),(1,1)$. No edges cross properly, but the pairing sums
$4+\sqrt5,3+\sqrt{10},5+\sqrt2$ have a unique largest value. No tree
can preserve all six.

Consequently, in both positive cases one wire source pays the planar
target price up to the loss above with $L=\Delta(V)$. The same tree
works at every tensor power, so subexponential term count and vanishing
relative norm error make the loss per copy tend to zero. This argument
does not handle a separate large grid error. The projections need not
preserve divisibility. Compare the [two-error single-cut proof](tensor-robust.md)
and the [common-profile theorem](tensor-cuts.md#uniform-cut-profile).
The [arithmetic laminar argument](tensor-laminar-field.md) instead
eliminates columns using a valuation. It handles divisible errors
and gives a separate estimate when both errors occur.
