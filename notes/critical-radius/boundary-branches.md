# Boundary branches and critical line walks

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

This is a written proof outside Lean. For order seven it includes a
reproducible finite computation in Lean with integer arithmetic. The
geometric argument uses the computed output and has not been formalized.

## Result

Take a matching order $n$ with an infinite-range switch walk at its
critical physical radius $R$. Suppose the walk lies on finitely many
lines. As in [the interval reduction](interval-closed-cycles.md#application-and-remaining-question),
pass to an injective ray and a parallel tail. Use the physical scale,
with steps of length two and a unit vector along the lines. In these
coordinates the perpendicular offsets from the phase have the form
$Y+h_i$ with $h_i$ algebraic. Index **distinct** heights by $i$. Drop
empty and singleton slices and put
$$
b_i=\sqrt{R^2-(Y+h_i)^2}>0 .
$$
The direction is algebraic since the ray has distinct positions on one
line and their difference is algebraic.

**Theorem.** Assume one of these conditions.

* $n=7$.
* $n$ is even, $n\ge8$ and $R^2<1+9\tan^2(\pi/n)$.
* $n$ is sufficiently large and odd and $R\le1+\theta^2+C\theta^4$,
  with $\theta=2\pi/n$ and a fixed constant $C$. The cutoff can depend on $C$.

If $R$ is transcendental, then there are integers $m_i$ with
$$
m_i\in\{0,1,2\},\qquad
\sum_i m_i\ \text{even and at least }8,\qquad
\sum_i m_i b_i\ \text{real algebraic}. \tag{1}
$$
In particular **at most three distinct heights suffice for algebraicity**.
Also, if $b_i+b_j$ or $b_i-b_j$ is algebraic for distinct heights, then
$R$ is algebraic, regardless of the number of other heights. Indeed, at
a transcendental radius such a pair would leave all other half-widths
linearly independent modulo the span of the pair and the algebraic numbers,
by [the square-class argument](interval-closed-cycles.md#when-two-endpoint-coordinates-differ-by-an-algebraic-number).
Relation (1) could then have total multiplicity at most four.

The proof uses a local geometric condition which can be checked separately
at other orders.

## The boundary condition

Use switch vertices $(z,c)$ with $|z|\le R$ and $c\in\{-1,1\}$.
In a fixed layer the possible steps are the $n$ vectors
$2c\zeta^k$ with $\zeta=\exp(2\pi i/n)$, and each step changes
the layer. Reversing all signs is just a choice of convention. For even
$n$ both step sets coincide, so forget the layer and take the graph
on positions. Every walk in this graph lifts by alternating the layer.
An infinite-range projected walk gives an injective ray in the projected
graph, with the same line cover.

At a vertex over $|z|=R$ call an incident step **continuing** if it
starts an infinite simple path from that vertex. Equivalently its
neighbor lies in an infinite component after removing the vertex,
by local finiteness. Use the following condition.

* In each layer there are at most two continuing steps over $z$.
* At most one layer admits a two-sided simple path through $z$.

There is just one layer to check for even $n$. We prove the condition
for the orders in the theorem below.

## Restricting the graph to steps seen near a boundary point

Keep the labels of the ray, recording the line and, when needed, the
layer. A longitudinal coordinate on the line of height $Y+h_i$ lies
in $[-b_i,b_i]$. Each displacement, with its pair of labels, gives
an edge type, listed once up to reversal. The longitudinal shift is
algebraic. Discard a prefix so that all remaining labels and edge types
occur infinitely often.

Call a label endpoint *retained* if some subsequence of visits converges
to it. At any such endpoint, each incident step seen arbitrarily close
to that endpoint along the ray is continuing there. To see this, take
the corresponding subsequence of visits, orient the path in the
direction of the step and take a diagonal subsequence of longer and
longer segments. This works also for steps into the past, since the visit
indices tend to infinity. All limiting disk tests hold by closedness.
A repeated vertex in a fixed finite segment would amount to equality of
the layers and zero total displacement, already a repetition on the ray.
The limits of the forward and backward steps along a common subsequence
are distinct, since the ray is simple and the step list finite.
The same two-sided limit gives a two-sided simple path through the
point on this layer.
Consequently the boundary condition gives **at most one retained label
at each physical endpoint**, and at most two incident steps there that
occur arbitrarily close to it.

Make a finite interval graph as follows.

1. Keep the retained label endpoints. Move every other endpoint slightly
   inward, keeping the tail. There is slack at every moved endpoint.
2. Subdivide each edge type $e$ through a fresh label whose coordinate is
   the source coordinate of $e$. The two shifts are zero and $s_e$.
   Its interval imposes an additional restriction on the source coordinate.
   Choose its endpoints strictly outside the closed set of limiting
   source coordinates of traversals of $e$, in the fixed orientation.
   Choose the interval so close to the extrema of this set that it
   excludes a neighborhood of every retained endpoint incidence that
   does not occur arbitrarily close on the ray. For a target incidence,
   first subtract $s_e$. Any such incidence is at an extreme of the
   original source or target window, hence lies strictly outside the
   convex hull of the limiting coordinates when absent from that set.
3. All endpoints introduced or moved in these two steps can be chosen
   linearly independent modulo the rational span of the real algebraic
   numbers and the $b_i$. Choose them in succession in open intervals,
   avoiding a countable span. Call these endpoints *free*.

Only finitely many initial visits or traversals are lost. At each retained
endpoint of this new graph, all nearby vertices have degree at most two,
even under small changes of the endpoints. The omitted incident steps
have a fixed positive gap. Subdivision ensures there are no loop edges
at a label. Different observed incident steps give different geometric
neighbors before subdivision, since the displacement determines the
target line and layer.

An infinite component of the restricted graph gives an infinite switch
walk by taking an injective ray and suppressing the subdivision vertices.
The same implication holds after perturbing the intervals, as long as
the physical label windows remain in the appropriate disk slices.
A change of $Y$ does not alter any of the prescribed steps.

## Applying the interval rank argument

Suppose henceforth that $R$ is transcendental. Use the notation of
[Closed cycles and expansion of critical interval windows](interval-closed-cycles.md)
for the restricted graph. For an interval $[l,u]$ use two outward
coordinates $-l,u$. Write $x$ for the full vector of outward coordinates
at the given windows. The retained coordinates are the corresponding
$b_i$, and the remaining coordinates are free.

We detail the use of that argument for intervals with different left
and right ends. From the arc $r=R-t$, $y=y(t)$ through $(R,Y)$ take the
velocity of $B_i(R-t,y(t))$ for every retained coordinate at height $i$,
and zero velocity for every free coordinate. Write $v$ for this vector.
Every rational linear relation among the coordinates of $x$ with
algebraic constant has zero velocity. Indeed such a relation has zero
free coefficients by construction, and the arc preserves the others.
For small $\beta>0$ the systems
$$
x+tv+s\mathbf1,\qquad 0<t\ll1,\quad 0\le s\le\beta t \tag{2}
$$
fit strictly inside subcritical disk slices on all physical labels.
This follows by taking $y=Y+y'(0)t$, $r=R-\lambda t$ for a sufficiently
small $\lambda>0$, as in
[the motion argument](interval-closed-cycles.md#permitted-changes-of-the-windows).
The free physical endpoints have slack. At $s=\beta t$ the permitted
strict containment also holds throughout an open neighborhood of
the endpoint vector, with the same subcritical parameters.

Let $c$ be the critical positive-width cycle rank and $c_0$ its
closed-cycle counterpart. Use $M$ bounding finite critical component
sizes, with an additional size-gap property proved below. Write
$V,E_0,\chi,\chi_M$ for the total vertex and edge lengths and the two
reciprocal-size integrals. Put
$$
F=V-E_0-\chi_M,\qquad
J=-\tfrac12\left.\frac{d}{ds}\right|_{s=0+}F(x+s\mathbf1).
$$
For the diagram formed by the intervals of roots in infinite components,
write $P=\sum_C(\rho_C-1)$, using the period rank of each connected
component as in the linked proof. That proof gives
$$
J\ge P+c_0+2. \tag{3}
$$
Indeed it needs the motion (2), preservation of every fixed finite list
of rational-affine comparisons along $x+tv$, and the fact that uniform
expansion adds $s$ at either end of every nonempty test interval.
All hold here. The graph on roots in components larger than $M$ therefore
gives $k\le J-P$ for the rank $k$ along the expanded motion. Any fixed
closed cycle gains positive width there. The determinant argument rules
out rank $c_0$ along a sequence and rules out constant rank on a terminal
interval, giving (3). Neither the forest formula nor the determinant
argument requires centered intervals.

Here $P\ge2$. If a diagram component had rank at most two, take an
infinite ray in it. Its longitudinal coordinates at any given diagram
label lie in one translate of the group of integral period sums, by
subtracting a fixed path to the label. On projecting to physical
vertices the positions would lie in finitely many translates of a
collinear group of rank at most two. A basis coordinate has kernel of
rank at most one, hence is proper jointly with physical norm. The
[proper-height theorem](strip-persistence.md) would give algebraicity,
a contradiction. There is at least one diagram component.

## The coefficient of one endpoint

First enlarge $M$ so that in **all** sufficiently nearby systems there
are no component sizes between $M+1$ and $2M+1$, inclusive. For each
assignment of open or closed ends at the critical intervals, bound all
finite components by the
[anchor argument](interval-slices.md#finite-components-at-fixed-windows).
That argument works for each assignment. Components containing an
included endpoint, or adjacent before restriction to an excluded endpoint,
are handled by the finite list of such anchors. For the remainder all
tests are strict and the translation to the auxiliary half-open graph
works unchanged. Take the maximum of these bounds and one. If a forbidden
size occurred arbitrarily close, pass to a sequence of components with
the same finite shape relative to a chosen root and with converging
root coordinates. Only finitely many offsets occur at the bounded path
length. For the shape and all its possible neighbors pass to constant
answers to all membership tests. At a limiting endpoint the answer
specifies whether that end is included. Two tests at the same endpoint
of the same label have the same offset and give the same answer.
The limiting shape is thus a whole component for one of the assignments,
which contradicts the bound.

For sufficiently small rational $\varepsilon>0$, the graph eroded
by $\varepsilon$ has rank $c$ throughout a neighborhood of $x$ and
a common finite component bound. Indeed $c$ independent cycles survive
twice that erosion and the eroded physical intervals fit inside fixed
subcritical windows. Put
$$
A(w)=F(w)+D(w-\varepsilon\mathbf1)+2\varepsilon c ,
$$
where $D$ is the discarded measure in the finite graph forest formula.
By [the critical limit and erosion rule](interval-closed-cycles.md#bounding-how-fast-new-widths-can-grow),
$A$ is continuous, piecewise affine with rational coefficients and
algebraic constants, $A(x)=0$, and for small $t>0$
$$
A(x+tv+\beta t\mathbf1)=-2(J-c)\beta t . \tag{4}
$$
All formulas use just finitely many comparisons locally.

Choose a full-dimensional open cell of these affine formulas whose
closure contains $x+tv+\beta t\mathbf1$ along a sequence $t\downarrow0$.
There is one by finiteness and continuity, taking the arrangement of
all the comparison hyperplanes. The cell's affine formula vanishes at
$x$. Thus its coefficients on all free coordinates vanish and the same
affine formula vanishes at $x+tv$ by preservation of relations, whether
or not that point is in the cell. Equation (4) shows that the sum of
its coefficients is $-2(J-c)$. Since translating the entire graph
longitudinally changes none of the integrals or lengths, the sums of
the coefficients on left and right outward coordinates agree.

We claim that each retained coefficient is $0$ or $-1$. Take an interior
point $w$ of the cell sufficiently close to one of the expanded parameters
in (2) to have the strict physical containment there. All the graphs in
a neighborhood have a common finite size bound by containment in one
fixed slightly larger restricted graph still fitting the subcritical
slices. Increase the selected outward coordinate by a sufficiently small
$\delta>0$ within this neighborhood and cell.

Every affected component receives exactly one new vertex, both in the
full graph and separately in the $\varepsilon$-eroded graph. Indeed the
finite list of path offsets up to the common size bound gives a positive
lower bound on the distance between distinct coordinates of the same
label in one component, when such pairs occur. Take $\delta$ smaller than
that bound. For each new vertex let $d$ be its degree, $q$ the number
of distinct old components it joins, and $q_s$ the number of those
components of size at most $M$. Let $e_s$ be one if the new component has
size at most $M$, zero otherwise. In the eroded graph use $d',q'$ for
the corresponding counts at the new vertex translated inward by
$\varepsilon$.

The changes in $F$ and in the eroded $D$, per new vertex and integrated
over the added interval, are respectively
$$
1-d-e_s+q_s,\qquad d'-q'.
$$
For the first formula, count the added vertex and its incident edges,
then the change of the number of small components. For the second,
the total cycle dimension in a finite component is edges minus
vertices plus one, and its integral over component representatives
is $D$ by the forest formula. These component calculations give the
integrals directly. Partition the added interval by the finitely many
tests for the old and new component shapes, using the common size bound.
On each open cell all affected vertices and edges are translates of the
new vertex. Different new vertices have disjoint affected components.
Thus summing the reciprocal weights over these translates counts each
component once. The same argument works in the eroded system.
The tests are constant on the interior of the added interval for
sufficiently small $\delta$. In fact their bounds are fixed, or a
translated copy of the one moving endpoint. A fixed bound different
from the old endpoint stays away, a coinciding fixed bound is at the
old end of the added interval, and a moving bound that coincided
is at the new end. This applies also in the eroded system.

The eroded increase satisfies
$$
0\le d'-q'\le d-q .
$$
Translate the old eroded graph toward the selected end by
$\varepsilon$. Its vertices and edges then belong to the old full graph.
The new eroded vertex maps to the new full vertex, and its incident
edges to a subset of the full star. Old connections between its neighbors
remain connections. Adding neighbors and identifying connected classes
can only increase the number of neighbors minus the number of classes.

Write $q_l=q-q_s$. The total change per vertex in $A$ is at most
$1-e_s-q_l$. If $q_l>0$ this is nonpositive. Otherwise the new component
has size at most $2M+1$, since $d\le2$, so the size gap gives $e_s=1$.
The change is also at least $-1$. If $e_s=0$, this follows from $d\le2$.
If $e_s=1$ and $d>0$, then $q_s\ge1$, and for $d=0$ the change is zero.
The per-vertex result is an integer constant over the added interval
up to its ends. This proves the coefficient claim.

Collect the negatives of the coefficients by physical height. At most one
retained label occurs at each of the two physical endpoints, giving
$m_i\in\{0,1,2\}$. The affine formula vanishes at $x$ with algebraic
constant, and its free coefficients vanish. Hence
$\sum_i m_i b_i$ is algebraic. Moreover
$$
\sum_i m_i=2(J-c)\ge 2(P+2)\ge8
$$
by (3), proving (1).

## The bound within one layer

Suppose $n\ge8$ and $R^2<1+9\tan^2(\pi/n)$. Put $\theta=2\pi/n$
and $\alpha=\arccos(1/R)$ for $R\ge1$. This argument applies within
either layer at odd orders as well.
At a point of norm $R$, steps of the form $-2w$ with $w$ an $n$th
root of unity are possible only when the direction of $w$ is within
$\alpha$ of the point's direction. The hypothesis on $R$ gives
$\tan\alpha<3\tan(\theta/2)$, hence $\alpha<3\theta/2$ by strict
convexity of tangent on $[0,\pi/2)$ and $n\ge8$.
There are at most three allowed directions. If three occur, rotate the
middle one to $1$ and write the point as $R e^{i\delta}$. Then
$|\delta|\le\alpha-\theta$.

A second step after $-2$ other than reversal would give
$|R e^{i\delta}-2+2e^{ik\theta}|\le R$ for some $1\le k<n$.
Expanding squares and dividing by $2\sin^2(k\theta/2)$ in the resulting
cosine comparison gives
$$
2\le R\bigl(\cos\delta-\cot(k\theta/2)\sin\delta\bigr)
\le R\frac{\sin(\theta/2+|\delta|)}{\sin(\theta/2)} .
$$
The last numerator is at most $\sin(\alpha-\theta/2)$ before the factor
$R$. Thus
$$
2\sin(\theta/2)\le \sqrt{R^2-1}\cos(\theta/2)-\sin(\theta/2),
$$
contrary to the hypothesis. The middle neighbor cannot continue.
This proves the first part of the boundary condition, which suffices
at even orders.

## Large odd orders

Under the stated asymptotic bound, $R^2\le1+2\theta^2+O(\theta^4)$
and $9\tan^2(\theta/2)=9\theta^2/4+O(\theta^4)$, so the within-layer
argument applies. To compare the two layers, project $(z,c)$ to
$Z=-cz$. The folded steps are $Z\mapsto 2\zeta^k-Z$. The projection
has finite fibers, so an infinite simple path projects into an
infinite component. Local finiteness gives an injective folded ray
from its starting point. By [angular localization](angular-localization.md)
its direction lies within $O(\theta^{4/3})$ of an $n$th root of unity.
The two starting points over the same $z$ are antipodal. At odd orders
the least angular distance between a root and a negative root is
$\theta/2$, which exceeds twice this error for sufficiently large $n$.
Thus at most one layer can have such a path.

## Order seven

Use $R_0=1.62358$, strictly above the
[proved upper bound](../order-seven/seven-close-pair.md).
Any finite path at a boundary point $Ru$, $|u|=1$, stays valid with
the same displacements from $R_0u$. Indeed, $\lvert Ru+d\rvert\le R$
is equivalent to $|d|^2+2R\operatorname{Re}(\bar u d)\le0$.
Increasing $R$ preserves this inequality. Rotations by $\pi/7$ interchange
the two sets of steps and swap layers, and conjugation preserves them.
Both parts of the boundary condition concern the unordered pair of layers.
It therefore suffices to test $u=e^{i\phi}$ with $0\le\phi\le\pi/14$.

We bound the number of incident steps whose neighbor can reach at least
88 vertices, including itself, after deleting the root. This is necessary
for a continuing step. Write $t=\tan(\phi/2)$. The elementary inequalities
$\pi<22/7$, $\sin x\le x$ and $\cos x\ge1-x^2/2$ on this range give
$0\le t<0.114$. Use 1,140 cells of length $1/10000$ with midpoints
$m/20000$ for odd $m$ from 1 to 2279. The parameterization
$$
u(t)=\frac{1-t^2+2it}{1+t^2}
$$
has speed at most two. Replacing the starting point by the midpoint
value changes it by at most $R_0/10000$.

The checker uses units of $10^{-9}$ for coordinates and the seven
integer pairs below for $2\zeta^k$. Their complex error in physical
coordinates is less than $10^{-8}$ each. This follows by comparing the
integers with twice the dyadic coordinates in
[the seven-root table and its error bound](../../TDCSG/CriticalRadius/SevenClosePair.lean),
where the error per unit root is at most $8\cdot10^{-15}$. Each
coordinate differs from twice the dyadic value by less than one unit
of the integer grid.
Since
$$
R_0/10000+88\cdot10^{-8}<0.0002 ,
$$
checking membership at radius $1.62378$ includes every true path
of length at most 88 from the root for every angle in that cell.
The predicate below clears the denominator of $u(m/20000)$.

A state key consists of the seven signed step counts. The sum of
the counts alternates between zero and the initial sign, so the key
determines the layer as well as the true displacement. The zero key
is marked visited to remove the root. Distinct true states have distinct
keys. The approximate displacements are determined by the keys too.
If a true neighbor component has at least 88 vertices, it contains
a connected set of 88 including the neighbor, reached in at most 88
steps from the root. The search includes this set or already reaches
its cutoff. Thus overcounting can do no harm. All numerical comparisons
in the code are integer comparisons.

Run the following block through Lean on standard input from the project
root. The result is $(2,1)$, the maximum of the larger count and the
maximum of the smaller count over the cells. This proves the required
boundary condition subject to the finite computation.

```lean
import Std

def directions : Array (Int × Int) := #[
  (2000000000, 0), (1246979604, 1563662965),
  (-445041868, 1949855824), (-1801937736, 867767478),
  (-1801937736, -867767478), (-445041868, -1949855824),
  (1246979604, -1563662965)]

def inside (m x y : Int) : Bool :=
  let d := 20000^2 + m^2
  let X := 1623580000 * (20000^2 - m^2) + d * x
  let Y := 1623580000 * (40000 * m) + d * y
  decide (X^2 + Y^2 ≤ (1623780000 * d)^2)

def largeBranch (m s : Int) (j : Nat) : Bool := Id.run do
  let zero := Array.replicate 7 (0 : Int)
  let (u,v) := directions[j]!
  if !inside m (s*u) (s*v) then return false
  let start := zero.set! j s
  let mut queue := #[(start, s*u, s*v, -s)]
  let mut seen := ((∅ : Std.HashSet (Array Int)).insert zero).insert start
  for i in [:88] do
    if h : i < queue.size then
      let (z,x,y,r) := queue[i]
      for k in [:7] do
        let (a,b) := directions[k]!
        let X := x+r*a
        let Y := y+r*b
        if inside m X Y then
          let w := z.set! k (z[k]! + r)
          if !seen.contains w then
            seen := seen.insert w
            queue := queue.push (w,X,Y,-r)
            if queue.size ≥ 88 then return true
    else return false
  return false

def branches (m s : Int) : Nat :=
  ((List.range 7).filter (largeBranch m s)).length

def checkSector : Nat × Nat := Id.run do
  let mut larger := 0
  let mut smaller := 0
  for i in [:1140] do
    let m := 2 * (i : Int) + 1
    let a := branches m 1
    let b := branches m (-1)
    larger := max larger (max a b)
    smaller := max smaller (min a b)
  return (larger, smaller)

#eval checkSector
```

## Scope

The argument leaves open the case of a relation of the form (1) on
four or more distinct heights. It does not show that an order-seven
critical walk has any finite line cover. The even-order condition is
a sufficient radius inequality for the local branch argument, and
is not assumed to hold for all even orders.
