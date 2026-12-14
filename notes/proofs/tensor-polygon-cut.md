# Recovering class polygons from cut ranks

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Fix a finite labelled sample $z_i$ of distinct known points in the
plane, with no three collinear. Partition its marks by $p$ and give
each class $C$ a natural weight $w_C$. Across a cut $A$ record
$$
H(A)=\sum_{C\cap A\ne\varnothing,\ C\setminus A\ne\varnothing} w_C.
$$
The geometric detector sees only the cuts
$A=\{i:\operatorname{Re}(e^{-it}z_i)>h\}$. It retains the cut labels.
There is no integration or averaging.

**Inverse theorem.** Two partitions give identical readings on all
these cuts if and only if their positive classes with at least two
members admit a bijection preserving both weights and convex hulls.
The class names, the weights of singleton classes and assignments
that leave this collection of weighted hulls unchanged are invisible.
The [classification](../../TDCSG/Tensor/PolygonCutInverse.lean)
is `observe_eq_iff` in `TDCSG.Tensor.PolygonCut`. All results below
are in Lean unless identified as deductions or open questions.

## Four readings through each pair

Let $A$ consist of the marks strictly left of $i\to j$. For $i\ne j$
take
$$
Q_{ij}=H(A+i)+H(A+j)-H(A)-H(A+i+j).
$$
Here $A+i$ adds mark $i$. All four cuts really are available.
The [half-plane construction](../../TDCSG/Tensor/PolygonCutLine.lean)
starts from signed doubled area with respect to $i,j$. Add a small
positive multiple of an affine function taking independently chosen
signs at $i$ and $j$. The other finitely many signs persist. Normalize
the normal vector to obtain the ordinary angle and threshold.
The type `Readings z` indexes the data only by cuts admitting such a
witness. The function `query` requires just this table and the known
sample in general position.

The [balance identity](../../TDCSG/Tensor/PolygonCutBasic.lean)
`total_balance` works even for overlapping supports and arbitrary
weights in a commutative additive monoid. A support containing both
marks pays once for each side empty of other members. Every other
support contributes zero to the difference. This computation needs
only $i,j\notin A$ and $i\ne j$. For natural weights the balance
proves that subtraction never truncates a negative answer.

For a partition, [`query_profile`](../../TDCSG/Tensor/PolygonCutEdge.lean)
therefore gives the following table.

| Pair | $Q_{ij}$ |
| --- | ---: |
| Different classes | $0$ |
| The entire class is the pair | $2w_C$ |
| Supporting edge of a class with at least three members | $w_C$ |
| Other chord of a class | $0$ |

## From edges to complete hulls

Join two sites when $Q_{ij}>0$. Orient a supporting edge so the
class lies to its left. The [slope argument](../../TDCSG/Tensor/PolygonCutCycle.lean)
starts from a rightmost point to find one edge in each nonsingleton
class. Given an edge, all remaining directions from an endpoint
lie in an open half-circle. In coordinates along the edge and
perpendicular to it, the extreme ratios of these coordinates give
the preceding and following edges. No three collinear ensures
uniqueness. Each observed vertex has one incoming and one outgoing
edge. The neighbours coincide exactly on a pair, so `weight` halves
the reading there and keeps it unchanged elsewhere.

Start at any observed edge. In its graph component maximize a real
linear functional. The two neighbours at the maximizing vertex span
a cone containing all points of that class, by the two supporting
inequalities. Therefore the maximum holds over the whole class.
For a pair this follows directly. Separation from the component's
compact convex hull would contradict that maximum. Thus
[`component_hull`](../../TDCSG/Tensor/PolygonCutHull.lean) recovers
the entire hull. Each measured endpoint can be strictly separated
from the rest of its class using one of the four cuts. Conversely
every mark whose deletion changes the hull must be in this component
(`mem_component_iff`). This gives one connected cycle per positive
class of size at least three and one isolated edge per positive pair.

If two tables of pair differences agree, the same graph components
recover the same hulls and weights. Conversely a support fits on
either side of a half-plane cut exactly when its hull fits on that
side. This includes the closed side on a tie. Summing over the
matched classes proves equality on every half-plane. Hence even
the finite table $Q$ is complete (`observe_eq_iff_query_eq`).

## An ambiguity and two ways to resolve it

The [seven-mark example](../../TDCSG/Tensor/PolygonCutExample.lean)
uses the origin and two triangles with vertices
$$
(1,0),(0,1),(-1,-1)\qquad\text{and}\qquad
(2,1),(-3,2),(1,-3).
$$
The origin is the centroid of each triangle. `Triangles.general`
checks distinctness and the determinants. Assign the origin to
either triangle. Even with unequal positive weights, all half-plane
readings agree. The two partitions differ on an unrestricted pair
test involving the origin and $(1,0)$ (`Triangles.ambiguity`).
This is a weighted partition example. Whether strict disk motions
at two radii realize such an ambiguity is open here.

* **Arbitrary cuts.** Set $A=\varnothing$ in the four-cut identity.
  Positivity now detects any two distinct members of a common positive
  class. One singleton reading gives the weight (`diff_empty_pos`,
  `singleton_weight`).
* **Two parallel boundaries.** Choose one projection $x$ taking
  distinct values on the sample. For $x_i<x_j$, write $H(i,j]$
  for the reading on $x_i<x_k\le x_j$, and similarly for other
  endpoint choices. The [strip theorem](../../TDCSG/Tensor/PolygonCutStrip.lean)
  `strip_next_iff` proves that
  $$
    H(i,j)<H[i,j)\quad\text{and}\quad H[i,j]\le H(i,j]
  $$
  holds precisely when $j$ is the next member of $i$'s positive
  class in this order. Indeed adjoining $i$ strictly increases
  a reading exactly when its class has positive weight, another
  member somewhere, and no member yet in the cut (`increase_iff`).
  These strip readings require a richer detector than one half-plane.
  On a finite sample the endpoint conventions can be implemented by
  moving the two boundaries into adjacent gaps.

As a deduction, each positive nonsingleton class is now a chain of
successive members. For a site with positive singleton reading,
extend a block to its right. The first failure of strict increase
detects its successor and can be found by binary search. If strict
increase persists to the end, this site is last in its class.

## Taylor ranks on one fixed sample

Take the two order-ten disks at $-1,1$ and the
[Taylor records](tensor-taylor.md) at depth $D$ in the earlier cores.
A class consists of marks joined by strict motions, which may pass
through unmarked sites. Let $h_C$ be its strict return order.
The [application](../../TDCSG/Tensor/PolygonCut.lean) applies
`Taylor.rank_tensor` to the base-eleven logarithm of the actual
flattening rank. It gives $H$ with $w_C=\lfloor D/h_C\rfloor$.

At depth ten every nonsingleton component has an observed edge
(`taylor_visible`). On any such edge, `taylor_hull` recovers the
sampled hull and `decode_order` divides ten by the decoded weight
to find the order. Theorems `taylor_eq_iff` and
`taylor_eq_iff_query_eq` compare two radii or depths on the same
placed sample. At lower depths a zero-weight class is invisible
even with arbitrary cuts. With the additional measurements above,
`arbitrary_test`, `arbitrary_order` and `taylor_strip_next` apply
directly to depth-ten ranks. These results recover neither the
chosen transport slopes nor the geometry of unobserved orbit sites.
