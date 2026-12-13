# Continuous flows on interval forests

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

This is a written argument outside Lean. Consider a finite collection
of vertex and edge labels with compact interval windows. An edge
occurrence joins two labeled positions by a fixed real translation.
Assume the closed graph is a forest, and every positive erosion has
uniformly finite components. Eroding by $\delta$ means restricting the
edge windows to points at least $\delta$ from their endpoints and
keeping isolated vertices. The translations generate a finitely
generated additive subgroup of $\mathbb R$.

A signed flow assigns a real-valued function to the occurrences of each
oriented edge type. Conservation means that the signed sum of
incident edge flows vanishes at each labeled position. If every edge
function is continuous when extended by zero off its window, a
conserved flow vanishes everywhere.

## The flux cut

Suppose an edge has flow with absolute value bounded below by $c>0$
in a neighborhood of a source $x_0$. The neighborhood is inside
its window by continuity and the zero endpoint values. For small
$\delta>0$ the source interval $J_\delta=[x_0,x_0+\delta/16]$ and
the corresponding edge occurrences survive erosion by $\delta$.

Assume all sources in $J_\delta$ are in distinct eroded components.
In each such finite tree, removing its marked edge splits the tree.
Sum the original conservation equation over one side of the cut.
The retained edges internal to the side cancel. Thus the absolute
flow across the marked edge, at least $c$, is bounded by the sum of
absolute flows on deleted edges incident to that tree.

Integrate over the source interval. For each deleted edge type and
each end, the same edge occurrence is charged at most once, since
its end belongs to one component. To see this as a bound on
integrals, enumerate finite translation paths to the charged
endpoints and partition the source interval by the first witnessing
path for each charge. Each path is a translation on a measurable
set, so the integral is bounded by twice the total absolute flow
over the deleted strips. Their lengths are $O(\delta)$ and the flow
vanishes at their endpoints. Consequently
$$
c\delta/16\le 2\sum_e\int_{\text{deleted strip of }e}|F_e|
=o(\delta),
$$
which is impossible for sufficiently small $\delta$. Thus some
same-label sources in $J_\delta$ are connected by a path in the
eroded graph. Their displacement has magnitude
$0<d_\delta\le\delta/16$.

## Two neighboring erosions

Compare the paths for $\delta$ and $\delta/2$. They and their reversals
can be translated to start near $x_0$ in the graph eroded by
$\delta/4$. In particular they can start anywhere in the interval
$[x_0,x_0+d_\delta+d_{\delta/2}]$. Moving either original source to
a point there shifts the path by at most $d_\delta+d_{\delta/2}$
or the width of $J_\delta$, whichever is larger. Both bounds are
smaller than the erosion margin $\delta/4$.

Starting at $x_0$, add $d_\delta$ below $x_0+d_{\delta/2}$ and
subtract $d_{\delta/2}$ otherwise. The positions remain in the
interval. If the ratio of the two displacements is irrational,
the positions are all distinct, contradicting finiteness in the
graph eroded by $\delta/4$. The displacements for all sufficiently
small dyadic erosions are therefore commensurable. They lie in one
finitely generated subgroup of $\mathbb R$, whose intersection with
a one-dimensional rational subspace is cyclic. Nonzero elements of
that intersection cannot tend to zero. This proves vanishing.

## Signed measures on edge occurrences

The map taking a finite conserved signed measure to its vector of
total signed masses on the edge types is injective. First discard
the atomic part. Conservation splits into atomic and atomless
parts under translations. An absolutely summable atomic
circulation on a forest is zero: cut at an edge and exhaust one
side by finite connected sets. The total absolute flux on their
other boundary edges tends to zero by summability.

If the total signed mass of each edge type is zero, the cumulative
mass functions of the remaining atomless measures are continuous
and vanish off their windows. Taking the primitive from
$-\infty$ commutes with translations, so the cumulative functions
are conserved. They vanish by the flow argument, which makes
the measures zero.

## Possible planar extension

For planar windows whose boundary strips have area $O(\delta)$,
try the same argument with a disk of radius $\delta/32$ and edge
functions whose zero extensions are continuously differentiable.
The lost flux would be $o(\delta^2)$ because the derivatives
also vanish at the boundary. The flux cut would give nonzero
small displacements in the same layer at successive scales.

The one-dimensional alternating walk has no direct planar analogue.
Instead translate the two return paths to the same source and
concatenate them in both orders. The paths stay in the eroded
windows if all displacements fit inside the erosion margin, and
have the same endpoint. The forest forces the two label words to
commute after cancelling adjacent inverse edges. If their reduced
words are powers of a common word, their displacements are
commensurable. This would give the same contradiction in a
finitely generated subgroup of the plane.
