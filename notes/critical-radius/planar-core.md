# Smooth patches of a critical orbit

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

This is a written proof outside Lean. Take matching order $n$, common
radius $R>0$ and $q=\exp(-2\pi i/n)$. Suppose the group is infinite and
write $2m=\varphi(n)$, so $m\ge2$. A curve patch means a nonempty
relatively open part of a set contained in a regular embedded curve.
It need not contain any interval of that curve.

There are two different minimality conditions.

* A **minimal restriction** is compact, supports an infinite orbit using
  only active forward turns that stay in the set, and has no proper compact
  subset with this property. This is the condition in
  [RestrictedOrbit.lean](../../TDCSG/CriticalRadius/RestrictedOrbit.lean).
* A **minimal strict set** is a minimal compact subset of the infinite
  full-orbit locus that is invariant under all strict turns and contains
  an infinite strict orbit. Here strict turns use the open disks. See
  [Minimal strict orbits with interior](strict-regions.md).

**Theorem 1.** Let $K$ be a minimal restriction. If it has a $C^s$ curve
patch with integer
$$
 s\ge\max(1,2m-3),
$$
then $K$ is covered by finitely many lines. For $s\ge2$ it suffices
that the curve be $C^{s-1}$ with derivative of order $s-1$ locally of
bounded variation. This includes a locally absolutely continuous or
locally Lipschitz derivative of that order. For example, a $C^2$ patch
with second derivative of bounded variation suffices for orders
$7,9,14,18$. The same line conclusion holds if $K$ is covered by
countably many such curves. With just $C^2$, in every order, the two
boundary circles meet $K$ in only finitely many points.

**Theorem 2.** Let $K$ be a minimal strict set. A $C^2$ curve patch
suffices to cover $K$ by finitely many lines at every order. More generally,
under a condition on secant directions and contacts below, $K$ is covered
by finitely many Lipschitz arcs.

**Theorem 3.** In either kind of minimal set, every nonempty relatively
open patch has positive $1/(m-1)$-dimensional Hausdorff measure. If
there is no finite line cover, the same is true of the projection of
each such patch onto **every** line normal to a nonzero element of
$\mathbb Q(q)$.

These theorems apply at the critical radius. The smooth cases reduce
to walks on lines. A line cover alone does not give algebraic transverse
offsets relative to the phase, as required by the
[algebraic slice criterion](interval-slices.md).

## Keeping the orientation in a minimal restriction

Lift a physical point $p$ to a state $(z,j)$ with $p=q^jz$ and
$j\in\mathbb Z/n\mathbb Z$. A turn about $c=\pm1$ adds $1$ to $j$ and
adds $(q^{-j-1}-q^{-j})c$ to $z$. Thus there are finitely many
translations, all in $\mathbb Z[q]$. A disk test in this frame is
$|z-q^{-j}c|\le R$. Lifting a word does not change any of its tests.

Choose a simple infinite restricted ray in $K$ by finite branching and
lift it, recording the chosen centres. Take two-sided limits by moving
the root out along the ray, then a minimal nonempty compact shift-invariant
family $X$ of these limits. The compactness argument is the same as for
[limits of tree paths](critical-tree-words.md). Each member is a closed-disk
walk with physical points in $K$. A repeated lifted state would require
zero translation and equal layers on a fixed block and would already occur
on the original ray. Thus every member has infinitely many physical points
since each physical point has at most $n$ lifts.

Let $M$ be the compact set of root states of $X$. Its physical projection
is all of $K$ by minimality of the restriction. Every member of $X$
visits every nonempty relatively open patch of $M$ with bounded gaps.
Indeed its forward limit set is all of $X$ by shift minimality. The
preimages of the visit condition under the positive shifts therefore
cover $X$, and finitely many suffice. In particular the patch is visited
in infinitely many distinct states. Also, $M$ is covered by finitely many
translated copies of the patch with layer changes, by taking all inverse
words up to the visit bound. This argument uses no invariance of $K$
under turns that leave the restriction.

## A common tangent and a flat graph

Choose a single-layer patch $U$ of $M$ on a regular curve as in
Theorem 1. For now use the $C^s$ hypothesis. All its tangents at points of $U$ are parallel. To see this,
fix $a,b\in U$ and a relatively open neighborhood $V$ of $b$ whose
closure is in $U$. A member of $X$ visits a sequence of distinct states
of $U$ tending to $a$. Within a bounded number of further steps each
visit is followed by one in $V$. On a subsequence the intervening
translation is fixed. Hence the tangent at $a$ equals the tangent at
some point of $\overline V$, by taking the same limits of secants in
both places. Shrinking $V$ proves the claim by continuity.

Shrink $U$ inside the chart and use axes parallel and perpendicular to
this tangent. Write $y=f(x)$ for the curve. The first derivative vanishes
at every abscissa of $U$. Since this set has no isolated points,
successive difference quotients on it give $f^{(j)}=0$ there for
$1\le j\le s$. These equalities extend to its closure. We can work on
a compact subinterval inside the original chart by shrinking once more.
Taylor's formula with the uniform continuity of $f^{(s)}$ gives
$$
 |y'-y|=o(|x'-x|^s) \tag{1}
$$
uniformly for pairs of distinct points of $\overline U$ as $|x'-x|\to0$.

For $s\ge2$ this closure meets any circle in only finitely many points.
An accumulation would give a point on the circle with horizontal tangent.
At that point the circle has nonzero quadratic term, contradicting (1).
The finite cover by translates proves the boundary assertion in Theorem 1.

## Determining the direction arithmetically

Fix a member of $X$ and record its successive visits $z_1,z_2,\ldots$
to $U$ in the chosen layer. These are distinct and consecutive differences
belong to a finite subset of $\mathbb Z[q]$ by the visit bound. Every
conjugate of a difference among the first $2k$ visits is thus $O(k)$.

For two such differences $v,w$ the number
$$
 D=v\overline w-\overline v w
$$
is an algebraic integer. If nonzero then
$$
 |D|\ge c k^{-2(m-1)} \tag{2}
$$
with a fixed $c>0$. Indeed its absolute norm is at least one. The
physical conjugate pair contributes $|D|^2$ and each of the other
$m-1$ conjugate pairs contributes at most $O(k^4)$.

Choose a difference $v_k$ among the first $k$ visits with horizontal
separation at most $A/k$, using the bounded chart interval and the
pigeonhole principle for $k\ge2$. Comparing $v_k$ and $v_{2k}$, the
absolute determinant is $o(k^{-s-1})$ by (1), and $|D|$ is twice that
determinant. For $s+1\ge 2(m-1)$ this contradicts (2) unless the
vectors are parallel. Thus the directions of $v_{2^j}$ are eventually
constant as unoriented lines. By (1) they converge to the tangent.
The tangent is therefore parallel to some nonzero $u\in\mathbb Z[q]$.

## Counting distinct transverse coordinates

Use $Y(z)=\operatorname{Im}(\overline u z)$, a nonzero constant
multiple of the transverse coordinate up to a choice of origin. Among
the first $k$ visits let there be $L$ distinct values of $Y$. Join
successive values, identifying repetitions. This is a connected finite
graph on $L$ vertices. Each difference between two vertices is therefore
$Y(v)$ with $v$ a sum of at most $L-1$ signed steps from the finite
visit alphabet, by following a simple path. This bound uses $L$, even
if the number of visits is much larger.

For a nonzero such difference, $\overline u v-u\overline v$ is a
nonzero algebraic integer with every nonphysical conjugate $O(L)$.
The norm estimate now gives
$$
 |Y(v)|\ge c' L^{-(m-1)}.
$$
Choose one visit per value. Two of their horizontal coordinates differ
by at most $A/L$ when $L\ge2$, so their transverse separation is
$o(L^{-s})$ if $L$ is unbounded. This is impossible for $s\ge m-1$,
which follows from the hypothesis. Thus the entire visit sequence
has only finitely many transverse coordinates. Its density in $U$ gives
a finite line cover of $U$, which extends to $M$ and hence to $K$ by
the finite translated cover.

In particular, if the tangent is already known to be parallel to a
nonzero element of $\mathbb Q(q)$, one can clear a denominator and
use just $s\ge m-1$. The countable-curve version follows by covering
each regular curve by countably many compact subarcs and applying the
Baire theorem in $K$ to get a patch. The same Baire argument applies
to Theorem 2.

## Less regularity at the same exponent

Suppose $s\ge2$ and the patch is $C^{s-1}$ with derivative of order
$s-1$ locally of bounded variation. This means that the sums of absolute
increments over ordered partitions are bounded on each compact parameter
interval. The property carries over to the graph in tangent coordinates.
Indeed repeated differentiation with respect to the horizontal coordinate
uses $(1/x'(t))\,d/dt$ in any regular parametrization $(x(t),y(t))$
with $x'$ bounded away from zero. The resulting derivatives through order
$s-1$ are sums of products of bounded functions of bounded variation,
including $1/x'$. Lower derivatives are $C^1$ and the parameter change
is monotone.

The common tangent argument and the vanishing of all derivatives through
order $s-1$ on the compact trace $C$ of abscissas of $\overline U$
still apply. Both uses of (1) in the arithmetic proof require only that
among any $k$ distinct visits there be a pair with
$$
 |x'-x|\le A/k,\qquad |y'-y|=o(k^{-s})
$$
uniformly in the choice of visits. To see this, let $g=f^{(s-1)}$.
On each bounded gap of $C$ take the total variation of $g$ on its
closure. Their sum is finite by disjointness of the interiors and the
variation bound. The sum for gaps of length at most $A/k$ tends to zero
as $k$ increases.

Sort the $k$ abscissas. For a sufficiently large fixed $A$ at least
$k/2$ consecutive intervals have length at most $A/k$ for all large $k$.
On each of these $|g|$ is bounded by the sum of variations on the gaps
inside that interval, since $g=0$ on $C$. Each gap contributes to at
most one of these bounds. Hence on some such interval
$\sup |g|=o(1/k)$. Successive integration from its left endpoint,
where all the lower positive-order derivatives vanish, gives the required
vertical increment. This proves the stated improvement. The separate
circle-intersection argument still uses the uniform quadratic remainder
for a $C^2$ patch.

## A strict set in translation coordinates

We now prove Theorem 2. In the same finite frame lift use **all powers**
of each strict turn, so that strict paths can be reversed. Choose a
minimal compact strict-invariant subset $M$ above $K$ containing an
infinite strict orbit. Such a subset exists. Every candidate projects
onto $K$ by its minimality, since a projected infinite orbit is infinite.
An intersection of a decreasing chain still projects onto $K$ by
compactness of each fibre. A lift there of any point with infinite strict
orbit has infinite strict orbit, giving the chain condition.

Every infinite strict orbit in $M$ is dense, since its closure is
strict-invariant by persistence of strict moves on neighborhoods. Call
a point **regular** if its strict orbit is infinite. The regular points
are dense. To rule out isolated points we first prove a uniform bound.

### Bounded access to a patch

For every nonempty relatively open set $U\subset M$ there is a bound
$N$ such that every regular point reaches $U$ by at most $N$ strict
steps. Moreover $M$ is covered by finitely many translated copies of
$\overline U$ with changes of layer.

Fix $x\in M$. In its ambient full lifted orbit there are only finitely
many states on the boundaries of their own disk tests, by
[boundary finiteness](../../TDCSG/CriticalRadius/StrictOrbit.lean) and the
finite fibres. Thus in this full orbit there are only finitely many
strict components. If there is no boundary test with equality, there
is only one component. Otherwise each strict component meets a boundary
equality, by stopping just before the first non-strict step of a full
path to one. Hence the union $T$ of the finite strict components in
this orbit is finite.

If $x$ is regular, a strict path into $U$ persists nearby in $M$.
Otherwise $x\in T$. At a point $y\in M$ sufficiently near $x$, every
regular orbit must exit the translated finite list $T+(y-x)$, with the
translation taken in position coordinates. Up to its first exit, every
strict step used at $y$ is valid as a closed step at the corresponding
state of $T$, since the finitely many tests that fail at $T$ still fail
nearby. A shortest exiting path has length at most $|T|$ by deletion of
repetitions. There are only finitely many candidate exit words at $x$.
Discard those whose endpoint at $x$ is outside $M$, since closedness
excludes them near $x$ as well. Each remaining exit ends at a regular
point of $M$ by definition of $T$. Append a fixed strict continuation
into $U$, valid nearby whenever the exit is used. This gives a local
bound for all nearby regular points. Compactness gives the uniform
bound, and closing the finite translated cover of the regular points
gives the assertion for $M$.

In particular a relatively open singleton would give a finite cover
by singletons, impossible in $M$. This proves the no-isolation assertion.

### The common directions of short secants

For $x\in M$ let $S(x)$ be the compact set of limits of unoriented
secant directions of two distinct states in its layer tending to $x$.
At regular points this set is a common set $S$ in the projective line.
Indeed a strict path acts locally as a translation in both directions,
so it preserves $S(x)$. The condition that a fixed direction belongs
to $S(x)$ is closed in $x$ by a diagonal choice of pairs. Density of
each regular orbit gives equality among the regular points.

Here are two sufficient hypotheses for the return argument.

1. Some patch of $M$ is on a $C^2$ curve.
2. The set $S$ omits a direction, and one connected component of its
   complement contains the tangent directions of **all** disk test
   circles at all their contacts with $M$, measured in frame coordinates.

In case 1, after taking a smaller single-layer patch, $S$ is a singleton
since a regular point in the patch has just the curve tangent as its
secant direction. By density and tangent continuity this is the tangent
at every point of the patch. The reasoning for (1) gives uniform
quadratic flatness on a compactly contained smaller patch. Bounded
access gives a finite cover by copies of its closure. Thus $M$ meets
the finitely many test circles in finitely many points.

In case 2 there are again only finitely many such contacts. If distinct
contacts on a fixed circle tend to $x\in M$, the access argument gives
a fixed translation along a subsequence carrying them to points of $M$
tending to a regular point. For regular $x$ use the identity. Otherwise,
first observe that the finite exit lists at $x$ give a cover of a
neighborhood in $M$ by the closed conditions that the translated exit
endpoint belongs to $M$. They cover all regular points there, hence all
points by density. Each retained word sends $x$ to a regular point. The
translated secants would put the tangent at $x$ in $S$, a contradiction.

In both cases the nonregular points of $M$ are finite. Each has a finite
strict orbit and an infinite full orbit, so that its strict orbit
contains a contact. Only finitely many finite strict orbits can do so.

## Inducing finitely many strict returns

Choose a regular point $x_0$ in the indicated patch in case 1, or any
regular point in case 2. Choose a vertical direction $d$ perpendicular
to the common tangent in case 1, or in the specified complementary
component in case 2. Work in one layer on a neighborhood of $x_0$
containing only regular points. On a smaller neighborhood $M$ is a
Lipschitz graph over a subset of the horizontal axis. Indeed $d$ is
absent from $S(x_0)$, so all nearby secants make an angle bounded away
from zero with $d$. In case 1 stay within the smooth patch.

Cut out a compact graph $B$ by a small closed rectangle centered at
$x_0$, with its top and bottom disjoint from $M$. This is possible by
the Lipschitz bound, taking the horizontal half-width sufficiently small
relative to the vertical half-height. Let $C$ be the compact set of its
horizontal coordinates, and use as $U$ its nonempty relative interior
in $M$. Choose $N$ by bounded access. Between states of $B$ consider
all strict return words of length at most $2N+1$, including their
inverses, requiring only that the two ends be in $B$. Each acts by a
translation on its domain in $C$. The generated relation on $B$ is
exactly strict connectivity there. For any strict path with ends in
$B$, attach paths of length at most $N$ from each intermediate state
into $U$. Reversing one attachment and following one step and the next
attachment gives the required short returns. Every class in $B$ is
infinite since each regular orbit is dense and $U$ has no isolated points.

Each return domain in $C$ is determined by finitely many cuts of the
real line, allowing arbitrary endpoint conventions. To prove this,
consider any $t\in C$ in the closure of the domain and its state $z$.
All the word's tests hold weakly at $z$ and each visited state belongs
to $M$, by closedness. Thus all equalities are contacts in $M$. Only
these equalities can affect the prefix tests near $z$. At points outside
the closure of the domain the assertion is automatic.

In case 1 each squared-distance test through $z$ has fixed strict signs
on the nearby portions of $C$ on each side of $t$. A nonzero horizontal
linear term decides this, or, at tangency, (1) leaves the positive term
$(t'-t)^2+o((t'-t)^2)$ for the difference of squared distances. In case
2 the line direction tangent to the pulled-back circle can be joined to
$d$ by a compact arc avoiding $S$. All sufficiently local secants avoid
this arc. When oriented by increasing horizontal coordinate they therefore
have the same strict sign of projection onto the circle normal, bounded
away from zero after normalization. Indeed a continuous unit normal to
the moving line direction starts horizontal and cannot have zero scalar
product with any of those secants. The linear term again decides the
sign on either side. Endpoint membership in the rectangle adds only the
vertical side cuts near a limit of valid returns, since its horizontal
sides miss $M$. Hence membership in the domain is locally constant on
each punctured side in $C$. A finite interval subcover by compactness,
including the centers and ends of the covering intervals as cuts, proves
the assertion. It applies to inverse words too.

## Propagating the gaps

A gap of $C$ is a bounded complementary interval with endpoints in $C$.
For a fixed short return $F$ only finitely many gaps with at least one
endpoint in its domain can fail to map to gaps with both endpoints
present. Gaps with exactly one endpoint in the domain contain a cut
in their closure. Each cut accounts for at most two. For a gap with
both endpoints present, the translated open interval has no point in
the inverse domain by injectivity and reversal. If it contains any
point of $C$, it must therefore contain a cut of the inverse domain in
its closure. These translated intervals for a fixed word are disjoint,
so there are again only finitely many exceptions.

Exclude the finitely many lengths of exceptional gaps over all the short
returns. A gap of any remaining length would propagate from one endpoint
throughout its infinite class, always with the other endpoint to its
right at that same distance. This would give infinitely many disjoint
gaps of a fixed positive length in a bounded interval, impossible. Each
excluded length also occurs only finitely often. Thus $C$ is a finite
union of compact intervals, allowing singletons. Bounded access carries
the resulting finite Lipschitz arc cover of $B$ to all of $M$ and hence
to $K$. In case 1 the derivative on the intervals is zero in tangent
coordinates, so the arcs are straight. This proves Theorem 2.

In case 2 the common secant set $S$ is connected. On an interior point
of a nondegenerate graph interval, the slopes of ordered secants in
any smaller open interval form an interval by continuity on the
connected set of ordered pairs. Intersect the nested closures as the
interval shrinks. Such an interior point exists because $U$ is infinite.
If $S$ is a singleton, every interior tangent exists and has that same
slope, giving straight arcs here too.

## A size bound without any curve hypothesis

Write $\alpha=1/(m-1)$. Fix a nonempty relatively open physical patch
and a nonempty single-layer open patch $U$ of the corresponding $M$
whose closure projects into it. In a minimal restriction take successive
visits to $U$ as above. In a minimal strict set take the class in $U$
of a regular point there. The same attachment argument as for $B$,
using bounded access to $U$, connects this infinite class by paths with
ends in $U$ of length at most $2N+1$. In either case there is a connected
infinite set $A\subset U$ under steps from a finite alphabet in
$\mathbb Z[q]$. We may take $A$ dense in $U$ by the respective
minimality arguments.

Consider either the identity map $P$ or $P(z)=\operatorname{Im}(\overline
u z)$ with $0\ne u\in\mathbb Z[q]$. In the latter case assume there is
no finite line cover. Then $P(A)$ is infinite, since otherwise
$\overline U$ would be covered by finitely many parallel lines, and
the finite translated cover would give a finite line cover of $K$.
Identifying equal images makes $P(A)$ a connected graph of finite
degree, with steps from the projected alphabet. Choose a simple ray
$w_1,w_2,\ldots$ in this graph. The steps from $i$ to $j$ need not lift
to a single walk, but their sum is $P(v)$ for a sum $v$ of at most
$|i-j|$ signed alphabet elements. For $i\ne j$ the norm estimates on
$v$ or on $\overline u v-u\overline v$ give
$$
 |w_i-w_j|\ge c|i-j|^{-(m-1)}
$$
with $c>0$ independent of the indices.

Consequently a set of diameter $r>0$ contains at most
$1+k(r/c)^\alpha$ of the first $k$ ray points, since visits are at
least $(c/r)^\alpha$ indices apart. For any finite open cover of the
compact set $P(\overline U)$ by sets of diameters $r_i$, summing and
letting $k$ tend to infinity gives
$$
 \sum_i r_i^\alpha\ge c^\alpha.
$$
The same bound holds for a countable cover by arbitrary sets. Enlarge
each to an open neighborhood increasing the sum by an arbitrarily
small amount, then take a finite subcover. This proves positivity of
the Hausdorff measure. Passing to physical coordinates multiplies the
chosen layer by a power of $q$ and preserves the family of directions.
Clearing a denominator and rescaling allow every nonzero $u\in
\mathbb Q(q)$. This proves Theorem 3.

## Scope

The argument leaves open minimal restrictions with no sufficiently
smooth patch. It also leaves open strict sets with all secant directions,
and those where contact tangents obstruct the single choice of order
used in case 2. In particular strict invariance was essential for
propagating the gaps. A translated point of a minimal restriction alone
need not stay in that restriction.
