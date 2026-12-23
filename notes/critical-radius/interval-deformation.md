# Accumulation of transverse offsets for critical interval walks

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

This is a written proof outside Lean. It uses the
[interval forest and rank formulas](interval-cycle-rank.md) and gives a
finite bound on successive sets of accumulation points. No assumption on
the number of continuing branches is needed.

## Statement

Fix a finite directed multigraph with real algebraic shifts on its edge
types. An occurrence of type $e:i\to j$ joins $(i,z)$ to $(j,z+s_e)$
when both vertices are present. Both directions are allowed. For real
algebraic $h_i$ use the windows
$$
 [-b_i(r,y),b_i(r,y)],\qquad b_i(r,y)=\sqrt{r^2-(y+h_i)^2}
$$
and take an empty window when $|y+h_i|>r$. Assume all components are
finite at every $0\le r<R$ and every $y$. Put
$$
 S=\{y:\text{some component is infinite at }(R,y)\}.
$$
Delete loops of zero shift. Write $d_i$ for the number of edge incidences
at label $i$, counting a remaining loop twice, and let
$L=\sum_i(d_i-1)_+$, with $a_+=\max(a,0)$.

**Theorem.** At every $y\in S$ with no singleton windows there are integer
multiplicities $a_i^-,a_i^+$ for the left and right endpoints, zero on
empty labels, such that
$$
 0\le a_i^\pm\le (d_i-1)_+,\qquad
 1\le m(y)=\sum_i a_i^-=\sum_i a_i^+\le L,\qquad
 \sum_{i:\ |y+h_i|<R}(a_i^-+a_i^+)b_i(R,y)\in
 \overline{\mathbb Q}\cap\mathbb R .
$$
There is a choice of the integer $m(y)$ with the following property.
For every sufficiently close $y'\in S$ different from $y$,
$$
                       m(y')<m(y). \tag{1}
$$
In particular a point of minimum multiplicity is isolated. When the
translated endpoint comparisons at $y$ have no ties between distinct
endpoints, the multiplicities at $y'$ are bounded by those at $y$
separately at every endpoint. The strict descent of the sum works
even with ties.

The set $S$ is compact. Starting with $S$ and repeatedly replacing the
current set by its set of accumulation points gives the empty set after
at most $L+1$ steps. If $R$ is transcendental, no $y\in S$ has a
singleton window and every $y\in S$ satisfies $m(y)\ge3$. For a graph realized by parallel
switch lines at the matching critical radius, the stronger bound is
$m(y)\ge4$. Thus an accumulation point of $S$ must have $m(y)\ge5$ in that case.

For the least radius at each offset, a transcendental local minimum
forces a strict increase and repeated changes in the cycle rank on one
side, even with endpoint ties. Without ties the multiplicity $m$ also
takes at least two different smaller values arbitrarily close on that
side. In the case $m=P+2$ of the final section, the minimum is approached
by algebraic offsets with algebraic threshold radii. The assertions
concern a fixed finite graph. They do not assert that $S$ is finite or
that $R$ is algebraic.

## Moving endpoints and two component cutoffs

Fix $y\in S$ with no singleton windows. Drop empty labels throughout a
neighborhood, and write $x$ for the vector of outward endpoint coordinates
at $(R,y)$. For general $w$ near $x$, label $i$ has interval
$[-w_i^-,w_i^+]$. Vary all coordinates independently, including those
equal at $x$. Call a system finite if every component is finite. This is
an open condition. In fact, if the finite sizes are bounded by $N$ at one
system, the existence of a component of size greater than $N$ is a closed
test. It is witnessed by $N+1$ distinct vertices in a ball of graph radius
$N$, using finitely many possible labels and offsets and a root in a
bounded interval. Distinctness of the vertices of any chosen template
is independent of the windows. The bound $N$ exists by the
[fixed-window argument](interval-slices.md#finite-components-at-fixed-windows).
This also gives compactness of $S$ by the same finite tests, allowing
labels to be absent, since $S$ lies in a bounded union of closed
intervals in $y$.

Choose $M\ge1$ bounding finite component sizes at $x$ for every choice
of open and closed ends. As in the
[size gap argument](boundary-branches.md#the-coefficient-of-one-endpoint),
for each fixed $N>M$ a neighborhood of $x$ has no components of sizes
$M+1,\ldots,N$. Indeed, a converging sequence of such bounded components
gives a fixed shape on a subsequence. The limiting membership answers
for its finitely many vertices and potential neighbors agree with some
choice of open and closed ends. Repeated tests of the same endpoint on
the same label at the limit use the same offset and hence agree before
the limit. This would give a forbidden finite component at $x$. In
particular use $N=1+\Delta M$, where $\Delta=\max_i d_i$. Enlarging
$M$ to any other fixed bound changes none of the size classifications
in a sufficiently small neighborhood.

Let $\chi$ be the integral of reciprocal component size, zero on infinite
components. Let $\chi_M$ restrict it to sizes at most $M$ and put
$H_M=\chi-\chi_M$. These functions are continuous, by finite ball tests
and the bound on the integral tail in
[the reciprocal-size argument](interval-cycle-rank.md#the-reciprocal-size-integral).
Write $V,E_0$ for total vertex and edge lengths. On finite systems let
$D$ be the total discarded length in the upper-clearance forest and
$k$ the rank of the signed counts of positive-width cycles. Use $c(x)$
for this latter rank at $x$, possibly an infinite system.

Choose a small positive rational $\varepsilon$ so that $c(x)$ independent
cycles survive double erosion and every label stays nonempty. The
$\varepsilon$-eroded graphs of all nearby $w$ lie inside $x$ and inside
a fixed strictly subcritical graph at the same height parameter. Thus
they have a common finite size bound and rank exactly $c(x)$. Put
$$
 F_M=V-E_0-\chi_M,\qquad
 B_x(w)=D(w-\varepsilon\mathbf1)+2\varepsilon c(x),
 \qquad A_x=F_M+B_x.
$$
These are continuous functions given locally by finitely many
rational-affine formulas with algebraic constants. The tests use
translated endpoints, with the fixed rational erosion absorbed into
the offsets. At finite $w$,
$$
 H_M=F_M+D,\qquad
 H_M-A_x=D-B_x .
$$
Here $B_x$ sums the $c(x)$ discarded widths greater than $2\varepsilon$,
by the [erosion rule](interval-cycle-rank.md#fundamental-cycles-in-a-uniformly-finite-graph).
In particular $D=B_x$ if $k(w)=c(x)$. For $w=x-t\mathbf1$ with $t>0$
small, this equality holds because the rank is $c(x)$ by inclusion and
these systems fit in strictly subcritical windows. Taking limits gives
$A_x(x)=H_M(x)=0$.

Call $w$ generic if no two distinct endpoints translated by sums of
signed shifts coincide, allowing also rational offsets. The exceptional
set lies in countably many proper hyperplanes. At a generic $w$ the fixed tests for
$F_M$ and $B_x$ have stable combinatorics, giving affine formulas on a
neighborhood. At a generic finite $w$ a common size bound works nearby,
so the rank is also locally constant by the finite cycle tests.

At a generic $w$, possibly with infinite components, increase one outward
coordinate slightly. For each new vertex let $d$ be its degree and $q$
the number of old components it joins. Let $q_M$ count the joined
components of size greater than $M$ and $e_M$ be one if the result has
size at most $M$ and zero otherwise. Here the result is computed by adding
just that vertex. If $q_M=0$ the resulting component has at most
$1+\Delta M$ vertices and is small by the gap. To apply the gap, take
the added interval so short that no two new vertices can occur together
on a connected set of size at most $2+\Delta M$. This uses the finite
list of possible nonzero offsets of bounded paths. The derivatives in
that coordinate are
$$
 \partial\chi_M=e_M-(q-q_M),\qquad
 \partial F_M=1-d-e_M+q-q_M
              =-(q_M-1)_+-(d-q). \tag{2}
$$
Indeed each old small component joined is lost and a new small component
is counted exactly in case $e_M=1$. No other small components change.
The small shapes are fixed translates over the short added interval
except possibly at its ends, by genericity and the finite tests. Summing
the reciprocal weights over these translates counts each small component
once. The separate numbers of distinct large components need not be
locally constant. The formula only uses the number of distinct small
ones and whether any large one occurs.

In a finite system this argument applied with a cutoff exceeding the
local bound on all sizes gives $\partial\chi=1-q$, hence
$\partial D=d-q$ and $\partial H_M=-(q_M-1)_+$. In the finite eroded
system write $d',q'$ for the corresponding numbers. Translating toward
the selected end by $\varepsilon$ takes the old eroded graph into the
old full graph and matches the new vertices. Its neighbors remain
neighbors and their old connections persist. Therefore
$0\le d'-q'\le d-q$, even if the full system is infinite. In particular
$$
 0\le -\partial A_x
  =(q_M-1)_+ + d-q-(d'-q')\le (d_i-1)_+ . \tag{3}
$$
For the upper bound, if $q_M>0$ use $q_M\le q$, and if $q_M=0$ use
$q\ge1$ whenever $d>0$. This proves integrality as well. The same
translation argument orders the derivatives of $D$ at any two positive
erosions giving finite systems.

## Period ranks in the diagram of large components

At generic $w$ near $x$ form the diagram for components of size
greater than $M$, as in
[the expansion argument](interval-closed-cycles.md#a-lower-bound-on-the-decrease-of-the-reciprocal-size-integral).
On each original label the set of such roots is a finite union of closed
intervals by the ball test. Make its maximal intervals the diagram labels,
and include one edge per original type and pair of intervals it connects.
These intervals have positive length by genericity. Each test interval
has its lower bound from a left endpoint and its upper bound from a
right endpoint. This also holds for each maximal interval of the union.
The same finite tests give stable diagram combinatorics locally.

For a connected diagram component $C$ let $N_C,E_C$ count its labels and
edges, $k_C$ be its positive-width cycle rank, and $\rho_C$ be the rational
rank of the shift sums of its integral circulations. In every sufficiently
nearby generic system,
$$
                         \rho_C\ge2. \tag{4}
$$
There are only finitely many possible diagrams from the test for $M$.
If $\rho_C\le1$, the finitely generated group of periods is discrete.
At any fixed diagram label, coordinates reached from a given vertex differ
by periods, so bounded windows give a uniform bound on the sizes of all
occurrence components in that diagram component. This bound is independent
of the moving endpoints. Taking the maximum over the finite list and
using the size gap excludes all such components.

Write $\partial_{\mathbf1}$ for the derivative under uniform expansion.
Every diagram interval and nonempty edge interval expands by the same
amount at each end. The diagram is exactly the restriction to large
components. Whenever all occurrence components in $C$ are finite, this
remains true nearby by the closed ball test and the finite bound in
$C$. Denoting its reciprocal-size integral by $H_C$, the forest and
erosion formulas give
$$
 -\tfrac12\partial_{\mathbf1} H_C
 = E_C-N_C-k_C\ge\rho_C-1\ge1.
$$
The first inequality follows because signed cycle counts lie in the
kernel of the period map on the circulation space of dimension
$E_C-N_C+1$. At least one diagram component persists, by taking a
segment with more than $M$ vertices on an injective critical ray after
its last endpoint visit. Thus at finite $w$,
$$
 h_M(w)=-\tfrac12\partial_{\mathbf1}H_M(w)
       =\sum_C(E_C-N_C-k_C)\ge1. \tag{5}
$$

Now take a second cutoff $M'\ge M$ for which the size gap up to
$1+\Delta M'$ holds locally at $w$. Call components of sizes between
$M+1$ and $M'$ medium and those larger than $M'$ huge, including the
infinite ones. Write $Q=\chi_{M'}-\chi_M$. Formula (2) gives
$$
 -\partial Q=(q_M-1)_+-(q_{M'}-1)_+\ge0.
$$
This holds at every generic $w$, including infinite systems. We need
the strict version
$$
 \partial_{\mathbf1} Q(w)=0\quad\Longrightarrow\quad
              \text{there are no medium components at }w. \tag{6}
$$

Equality forces all the coordinate derivatives to vanish. Thus no
single endpoint addition can join a medium component to a huge one.
This rules out a change from medium to huge within a diagram interval
as the root moves along it. Indeed, the tests for both size cutoffs
use only finitely many translated endpoints. At a change of membership,
exactly one potential vertex changes status by genericity, since tests on the same label with the
same offset refer to the same vertex. Read the change in the direction
that adds this vertex. If the root changes from medium to huge, a huge
old component must also participate by the $M'$ gap. This is precisely
an addition counted in (2) at the changing vertex's endpoint. To see
this, translate the configuration so that this vertex is at that
endpoint. All the other membership tests needed for the two cutoffs
are strict there, so adding a sufficiently short outward interval gives
the same merger on its interior. This contradicts equality of the
coordinate derivatives. At an event the closed convention gives the
value on the side including the vertex. At an outer end of the diagram
interval it must be the large side, since inclusion cannot decrease
component size. Thus the classification is constant on the whole
interval.

A diagram edge connects vertices in the same occurrence component,
so each connected $C$ is entirely medium or entirely huge. These
classifications persist locally, by the finite comparisons at generic
$w$. Hence $Q$ is locally the sum of the $H_C$ for the
entirely medium components. Each has strictly negative uniform expansion
derivative by (4)–(5). A zero derivative rules out all of them, proving (6).

## The integer that decreases

At a generic $w$ near $x$ put
$$
 m_x(w)=-\tfrac12\partial_{\mathbf1} A_x(w).
$$
By (3) its doubled value is the sum of nonnegative integral
endpoint multiplicities $-\partial A_x$. A common horizontal translation
preserves all functions in $A_x$, so the sums on the two sides agree.
This gives $0\le m_x(w)\le L$ and integrality. At finite $w$ we have
$$
                m_x(w)=h_M(w)+k(w)-c(x)\ge1
$$
by the erosion derivatives of $D$ and of the eroded term in $B_x$,
by (5), and by persistence of the $c(x)$ fixed cycles.

Define $m(y)$ to be the largest value attained arbitrarily close to $x$
at such $w$, allowing both finite and infinite systems. This maximum
is positive because small strict erosion followed by generic perturbation
gives finite systems. The definition is independent of the choice of the
cutoff and sufficiently small erosion. All sufficiently large fixed cutoffs
give identical $\chi_M$ near $x$, and
$m_x(w)=-\tfrac12\partial_{\mathbf1} F_M(w)-c(x)$ does not use the
erosion.
On a sufficiently small neighborhood $m_x(w)\le m(y)$. Select one of
the finitely many affine pieces of $A_x$ giving this largest value along
a sequence tending to $x$. It vanishes at $x$ by continuity. Its negative
coefficients give the asserted multiplicities and its algebraic constant
gives the width relation.

Consider another $y'\in S$ sufficiently close to $y$, with outward
coordinates $x'$. Take its cutoff $M'\ge M$ and erosion smaller than
$\varepsilon$. We have $c(x')\ge c(x)$ by persistence. At generic
$w$ tending to $x'$ with $m_{x'}(w)=m(y')$,
$$
 m(y)\ \ge\ m_x(w)
 =m(y')-\tfrac12\partial_{\mathbf1}Q(w)+c(x')-c(x)\ \ge\ m(y').
$$
Moreover $-\partial A_x\ge-\partial A_{x'}$ coordinatewise there,
by (2) and the ordering of the derivatives at the two erosions. If all
translated endpoint comparisons at $x$ are strict except for identities,
$A_x$ has a single affine formula near $x$. This gives the claimed
coordinatewise bound on the selected multiplicities at $y'$.

Suppose equality of the two integers holds. Then $c(x')=c(x)$, and (6)
excludes all medium components along the sequence of $w$. Continuity
gives $H_M(x')=H_{M'}(x')=0$. Eroding $x'$ by a sufficiently small positive
amount gives finite systems of rank $c(x)$ by inclusion and persistence.
There $D=B_x$, so taking limits gives
$$
                             A_x(x')=0 .
$$
The affine formula can be taken from one of the finitely many pieces
seen along the generic sequence tending to $x'$. Each such piece
has nonpositive coefficients with at least one strictly negative, by
(3) and positivity of $m(y)$. At $w_i^\pm=b_i(R,z)$ it is strictly convex
in $z$ on the neighborhood under consideration, since each nonempty slice has
$$
       \frac{d^2}{dz^2} b_i(R,z)=-\frac{R^2}{b_i(R,z)^3}<0 .
$$
Here $R>0$ since $S$ is nonempty. Each piece therefore gives at most two
zeros. Shrinking the neighborhood of $y$ excludes every one of these
finitely many zeros other than $y$ itself. This proves (1).

The set of parameters where any window is a singleton is finite. Away
from these exceptions, a point surviving $j$ successive operations of
taking accumulation points has $m(y)\ge 1+j$, by induction using (1)
and closedness of $S$. Thus after $L$ operations only some of the finite
exceptional list can remain. One more operation gives the empty set.

## The bound at a transcendental radius

Assume $R$ is transcendental. No $y\in S$ can have a singleton window.
Indeed, if $y=\sigma R-h_j$ for $\sigma=\pm1$, discard all singleton
labels. An injective ray has a tail avoiding their finitely many vertices,
so the remaining graph still has a positive width relation as above.
Along $z=\sigma r-h_j$ each positive squared width becomes
$$
           -2\sigma(h_i-h_j)r-(h_i-h_j)^2.
$$
Its slope is strictly positive since its value at $R$ is positive.
Thus the same positive combination of widths is strictly increasing
locally in $r$. Equality to the fixed algebraic constant isolates $R$
in a semialgebraic subset of the line over the real algebraic numbers,
which would make $R$ algebraic.

Let $J,P,c_0$ be as in
[Closed cycles and expansion of critical interval windows](interval-closed-cycles.md#setting-and-results),
using cutoff $M$ as above. Thus $J=-\tfrac12\partial_{\mathbf1+} F_M(x)$
uses expansion from the critical windows, $P$ sums the period ranks minus
one over the critical diagram components, and $c_0$ is the rank including
cycles with just one allowed translation. Then
$$
              m(y)\ge J-c(x)\ge P+2+c_0-c(x).
$$
The second inequality is the closed-cycle bound. For the first, the
[relation-preserving motion](interval-closed-cycles.md#permitted-changes-of-the-windows)
gives finite systems arbitrarily close to $x$ in which $F_M$ has uniform
expansion derivative $-2J$. In detail, take the motion there with
$s=\beta t/2$ in the interior of its expansion range. All tied comparisons
between translated left and right endpoints at $x$ break as under positive
uniform expansion. All other strict comparisons in the fixed tests for
$F_M$ persist. Any remaining ties are between endpoints on the same side
and persist under uniform expansion. A small generic perturbation therefore
keeps that derivative. Indeed the slopes of the ordered endpoints under
expansion are fixed by their sides, and any intervals opened between
previously tied endpoints on the same side have length of derivative
zero. The perturbed systems are still finite by openness. The identity
$m_x(w)=-\tfrac12\partial_{\mathbf1} F_M(w)-c(x)$ proves the first
inequality.

Every critical diagram component supports an infinite component, so
$P\ge1$. If every diagram edge realizes a legal switch on parallel lines
and projection to switch states has bounded fibers, each period rank
is at least three at a transcendental matching critical radius. Indeed
a ray in a component of smaller period rank would lie in finitely many
translates of a collinear group of rank at most two. This would give
algebraicity by the [proper-height argument](strip-persistence.md).
Consequently $P\ge2$ in that setting.

## Local minima of the radius as the offset varies

For the same finite graph, suppose an infinite component exists at some
radius and offset. Let $f(z)$ be the least radius giving one at offset
$z$. This is finite everywhere and $1$-Lipschitz. Changing the offset
by $u$ and increasing the radius by $|u|$ preserves every occupied
vertex by the triangle inequality. The minimum is attained by closedness
of the infinite-component condition, using the same ball tests as for
$S$. The function is positive since no graph at radius zero has
infinitely many vertices.

At each point $z$ with no singleton windows at $(f(z),z)$ define $m(z)$
by the preceding rule at that point. The definition and the comparison
of integers required finiteness below the given radius at that offset
only. Indeed every sufficiently small positive erosion there fits strictly
into windows of smaller radius at the same offset. By continuity of $f$,
the comparison on a neighborhood gives
$$
                         m(z')\le m(z).
$$
If equality holds, the proof of (1) up to the strict convexity argument
gives $A_x(x')=0$, now using $x'$ at $(f(z'),z')$. Hence the graph of
$f$ on the nearby set of equal integers lies on finitely many branches
of the form
$$
          \sum_i n_i\sqrt{r^2-(u+h_i)^2}=\gamma,\qquad
          n_i\in\mathbb Z_{\ge0},\quad \sum_i n_i>0,\quad
          \gamma\in\overline{\mathbb Q}\cap\mathbb R .
$$
Only the positive labels at $z$ occur. Keep just the equations through
$(f(z),z)$ by shrinking the neighborhood. Each left side is strictly
increasing in $r$, so each equation gives a unique local analytic function
of $u$. Two such functions either agree locally or have an isolated
intersection at $z$. In particular on any interval of constant $m$,
$f$ follows one analytic branch on each side of each point sufficiently
near that point, by continuity. Intervals of locally constant $m$ are
dense in the open set without singletons, since every open subinterval
has a point of minimum integer there.

**Local minimum test.** At a local minimum $z$ with $f(z)$ transcendental,
one whole adjacent open interval must satisfy $m(z')<m(z)$. There is no
singleton at $z$ by the preceding argument. Use the
[algebraic arc](interval-cycle-rank.md#the-critical-limit-and-the-rank-defect)
through $(f(z),z)$ with $r=f(z)-t$. It preserves all the finitely many
branch equations through the point for $t>0$ sufficiently small. The
second coordinate $u(t)$ cannot equal $z$ again because of the strict
increase in $r$ in any one of these equations. Its continuous image
therefore contains an entire adjacent open interval. If $m(u(t))=m(z)$,
one branch equation would hold both at $r=f(z)-t$ and at $r=f(u(t))$.
Uniqueness in $r$ would contradict local minimality.

Consequently local minima on intervals of constant $m$ have algebraic
radius, as do minima approached from both sides by equal multiplicities.

## A side of constant multiplicity

Assume that the positions of any two distinct indexed endpoints at the
minimum do not differ by a real algebraic number. This excludes coincident
positions too, even on different labels. An endpoint is indexed by its
label and side, and its position is the actual left or right end with
its sign. As before we exclude singleton windows.

**Theorem.** Suppose $m$ is constant on an open interval immediately to
one side of $z$, possibly with a different value at $z$. After shortening
that interval, $f$ agrees throughout it with a single analytic width-sum
branch through $(f(z),z)$, with an algebraic constant. Consequently at a
transcendental local minimum, on the side of strictly smaller multiplicity
found above, $m$ cannot be constant on any such interval.

We prove this in three steps. Write $x_0$ for the endpoints at $z$, fix
its cutoff $M$, and let $x_u$ be the endpoints at $u$ on the indicated
side. The side is taken short enough for the fixed tests at $x_0$.
Write $M_u\ge M$ for a cutoff at $x_u$.

### One formula for the cycles

On the open interval the rank $c(x_u)$ is constant. Indeed the comparison
of integers proved equality of these ranks locally whenever the integers
were equal. Write the common rank as $c_*$. At each $x_u$ consider the
module of positive-width cycle columns of a sufficiently small positive
erosion. It is independent of the erosion. Between any two such erosions
all graphs are finite of rank $c_*$, so the
[fixed-rank module result](interval-cycle-rank.md#a-fixed-module-and-its-width)
applies. This module is also locally constant along the interval. A fixed
small positive erosion works near each $x_u$, since the eroded systems
stay inside $x_u$, have a common finite size bound and retain $c_*$
independent cycles. Hence one module works on the connected open
interval.

Take a basis matrix at one such erosion. The determinant formula from
the same result gives a single continuous piecewise affine function
$B$ of the endpoints, with finitely many pieces and algebraic constants,
which agrees with $B_{x_u}$ on a neighborhood of each $x_u$. Indeed,
near each of these points the fixed erosion has rank $c_*$ and that same
module, and undoing the erosion in the determinant formula adds exactly
$2\varepsilon c_*$. The neighborhoods may depend on $u$.

In fact $B$ is affine near each $x_u$ sufficiently close to $x_0$.
Locally near $x_u$ the finite forest tests on its eroded graph give
only walls comparing two translated endpoints. If $B$ changes affine
formula across a facet there, the equality hyperplane of two distinct
formulas from the single determinant list must be such an endpoint
comparison. Indeed a relatively open part of the facet is covered by
the finitely many local comparison hyperplanes, so one contains the
facet. A comparison of an endpoint with itself cannot give a proper
wall. The global list gives only finitely many possible equality
hyperplanes of this form, none containing $x_0$ by the hypothesis on
endpoint positions. Avoid them by shortening the interval. A continuous
piecewise affine function which is not affine in an open ball must change
formula across some facet there, as is seen by joining generic points
by a segment avoiding the faces of codimension at least two. This proves
the assertion.

### Which way the branches turn

Fix $u$ on this shorter side and work near $x_u$. The function $F_M$
is affine near $x_0$ by the absence of endpoint ties in its finite
tests. Thus
$$
 A_{x_u}= F_M+B-Q,\qquad Q=\chi_{M_u}-\chi_M,
$$
where only $Q$ can change affine formula locally. We show that
$\partial_i Q$ is nondecreasing in every different outward coordinate
$w_j$, between generic points when the other coordinates are fixed.
Here $i,j$ index individual ends.

Use the added vertex at endpoint $i$ in (2). The list of its old
neighbors and which of them belong to components of size greater than
$M$ are fixed locally, in fact throughout a small neighborhood of $x_0$.
These are finite path tests at the selected endpoint with the new vertex
absent. One can evaluate them just outside the endpoint. The only
possible ties at $x_0$ use that same endpoint with zero offset, whose
membership answer is fixed by taking the outside. Thus the list stays
fixed even as the other endpoints vary. As $w_j$ increases, the large
neighbor components can only merge, and an already huge one stays huge
in the enlarged component. By (2),
$$
                  -\partial_i Q=(q_M-1)_+-(q_{M_u}-1)_+ .
$$
If there are no large neighbors, this is zero. Otherwise it is the number
of distinct large neighbor components minus the larger of one and the
number of distinct huge ones. Merging classes or promoting a medium
class to huge cannot increase this difference. The comparison can be
made using the same sufficiently short outward increment at both generic
points. This proves the asserted monotonicity.

Hence $\partial_i A_{x_u}$ is nonincreasing in $w_j$. Each local facet
of the finite tests has equation $w_i+w_j=\gamma$ for opposite sides
or $w_i-w_j=\gamma$ for the same side, with $i\ne j$. Continuity forces
the gradient change across the facet to be a multiple of its normal.
For a sum, the multiple in the direction of increasing sum is nonpositive
by the preceding monotonicity. For a difference, the multiple in the
direction of increasing difference is nonnegative, since increasing
$w_j$ crosses the wall in the reverse direction. Thus sum walls have
downward changes of slope and difference walls have upward changes.

Keep just the local walls through $x_u$. Translate the origin to $x_u$,
so the affine formulas become linear on cones. In the open cone where
all the sum comparisons have positive increment, the function is convex.
Only difference walls are crossed there and every slope change on a
generic segment is upward. Continuity gives the same conclusion for
all segments. If there are no sum comparisons, use the whole space.

Every local full-dimensional cell attaining the maximum
$m(u)=-\tfrac12\partial_{\mathbf1} A_{x_u}$ has its linear formula
represented in that open cone. To see this, start in the cell and
move in direction $\mathbf1$. Choose a generic starting direction so
the crossings occur one at a time, and scale the start close enough
to the origin to stay in the local neighborhood. No difference wall
is crossed. Every actual change of formula across a sum wall would
strictly increase the integer, impossible by maximality. This is where
it is useful to include cells with infinite components when defining
$m$. All formulas in the open cone have the same integer since crossing
a difference wall preserves it. Convexity there expresses the function
as the maximum of these linear formulas. Moreover, on *any* maximal
cell its own formula dominates all the others just identified. Adding
a multiple of $\mathbf1$ moves it into the open cone without changing
its formula, and all the compared formulas have equal slope along
$\mathbf1$.

For every sufficiently close $v$ on the constant side, the equality
comparison of integers gives $A_{x_u}(x_v)=0$ with $x_v$ in the closure
of a cell attaining the maximum at $x_u$. Therefore the maximum of these
affine formulas at $x_v$ is zero. Each formula decreases strictly in
the radius at fixed offset, since its negative endpoint coefficients
are nonnegative and not all zero. Its zero gives an analytic branch.
Consequently **$f$ locally equals the maximum of these analytic
branches**. At any switch of branches the one-sided derivative can only
jump upwards, in either choice of orientation of the offset axis.

### Finitely many analytic slope fields

Parameterize the side by $u=z+\sigma t$ with $t>0$ and $\sigma=\pm1$,
and write $g(t)=f(z+\sigma t)$. Each analytic piece of $g$ has slope
$G_n(t,g(t))$, where
$$
 G_n(t,r)=\frac{\sum_i n_i\sigma(z+\sigma t+h_i)/b_i(r,z+\sigma t)}
                 {\sum_i n_i r/b_i(r,z+\sigma t)} .
$$
Only finitely many vectors $n$ occur by (3), adding the two endpoint
multiplicities on each label. These fields are analytic on a common
neighborhood of $(0,g(0))$. On every compact interval in the open side
there are only finitely many branch changes by the local maximum
description and analyticity. The constants in the branch equations
might a priori change without bound as $t$ decreases to zero.

For each $n$ let $\phi_n$ be the solution through $(0,g(0))$ of the
corresponding slope equation, given explicitly by keeping the weighted
width sum at its value there. These functions are analytic even if that
value is transcendental. We show that on a shorter side $g$ follows a
single such solution.

Start with the finite list of fields, and retain any sublist known to
account for all the open pieces sufficiently close to zero. If their
solutions do not all agree, let $k\ge1$ be the first order at which their
Taylor coefficients differ. All solutions have the same polynomial
through order $k-1$. Then $g-\phi_n=O(t^k)$ for each remaining $n$.
Indeed $g$ is Lipschitz. At almost every $t$ its derivative comes from
some remaining index $j$. At that $t$,
$$
 |g'-\phi_n'|\le C|g-\phi_n|+ C' t^{k-1}
$$
by the uniform local Lipschitz bound of the fields in the second
variable, $\phi_j-\phi_n=O(t^k)$ and
$\phi_j'-\phi_n'=O(t^{k-1})$. Integrating from zero and bounding the
error by its supremum up to $t$ gives the claimed estimate for $Ct<1/2$.

The field values along $g$ thus differ from $\phi_n'$ by $O(t^k)$.
For two distinct groups of order-$k$ coefficients their order on the
graph of $g$ is strictly the order of those coefficients for all small
$t>0$. As the derivative can only jump upwards, the group index along
the open pieces can only increase with $t$. Hence one group accounts
for a whole shorter side. Repeat within that proper sublist. Finiteness
eventually leaves a list with a common solution $\phi$. The same
integrated estimate with error term zero gives $g=\phi$ locally.

Select any one open analytic piece on that shorter side and its actual
width-sum equation with algebraic constant. The equation holds on the
whole side and at zero by analytic continuation. This proves the
single-branch assertion.

Finally, at a transcendental local minimum take the decreasing-radius
arc from the local minimum test. If the side containing its offset
image had constant multiplicity on a short interval, the single
branch equation through the minimum would persist on the arc. The
uniqueness of radius in this equation again contradicts local minimality.
Thus different integers occur arbitrarily near the minimum on that side.

## The cycle rank must change on the descending side

Let $z$ be a local minimum of $f$ with $R=f(z)$ transcendental. Write
$x_u$ for the outward coordinates at $(f(u),u)$ and $c_u=c(x_u)$.
Call a side **descending** if it is covered arbitrarily close to $z$
by an arc $(R-t,u(t))$ as in the local minimum test, preserving each
fixed semialgebraic predicate over the real algebraic numbers true at
the minimum on a sufficiently short terminal portion. More precisely, for each sufficiently
small $t_0>0$ the image of $0<t<t_0$ in the offset coordinate must contain
an adjacent open interval on that side. At least one side is descending
by the arc argument. The radius that decreases here is the one on the
auxiliary arc, while the actual threshold stays at least $R$.

**Theorem.** On every descending side, for all sufficiently close $u$
we have $c_u>c_z$. Moreover $c_u$ is not constant on any adjacent open
interval. Neither conclusion requires absence of endpoint ties or
absence of medium components.

Take a cutoff $M$ at $x_z$ and use it throughout a small neighborhood.
For each nearby $u$ there are generic finite systems tending to $x_u$ of
rank exactly $c_u$. First erode by a sufficiently small positive amount.
The resulting graph has rank $c_u$ by inclusion and persistence, and
fits in a smaller radius at $u$. Perturb generically by less than the
erosion, keeping the witnesses and strict containment in a smaller
radius. In these systems, sufficiently close to $x_u$,
$$
                  F_M+B_{x_u}=H_M.
$$
Indeed the discarded measure equals $B_{x_u}$ there. Consequently
$F_M(x_u)+B_{x_u}(x_u)=H_M(x_u)\ge0$. This uses the old cutoff $M$
even if it no longer bounds all finite components at $x_u$.

Suppose first that $c_u=c_z$ along a sequence tending to $z$ on the
descending side. Near these $x_u$, on the generic finite systems just
chosen, $D=B_{x_z}$ as well. Thus we can use a single function
$B=B_{x_z}$ with finitely many affine pieces. Suppose instead that
$c_u$ is constant on an entire adjacent open interval. The
[fixed module argument above](#one-formula-for-the-cycles) again gives
a single function $B$ with finitely many affine pieces, equal to
$B_{x_u}$ locally at every point of that interval. This part of the
argument uses only the constancy of $c_u$. We do not need the further
conclusion about absence of walls. Take a sequence in this interval
approaching $z$.

In either case, after passing to subsequences we obtain one affine
formula $T$ for $F_M+B$, realized at generic finite systems arbitrarily
close to each selected $x_u$, with
$$
                T(x_u)=H_M(x_u)\ge0,\qquad T(x_z)=0.
$$
The last equality follows by continuity of $H_M$. On the generic
neighborhoods used to select the formula, $F_M+B=H_M$ since the
cycle rank is locally constant there. By (2) and (5), $T$ has
nonpositive coefficients with at least one strictly negative. Its
constant is algebraic. Thus $T$ is strictly decreasing in radius
when evaluated on the disk windows at a fixed nearby offset.
The decreasing-radius arc preserves its zero at $x_z$. For each
sufficiently close selected $u$, some $t>0$ on that arc has $u(t)=u$
and $T$ zero at the windows for $(R-t,u)$. Since $f(u)\ge R$, this
contradicts $T(x_u)\ge0$. The rank cannot drop below $c_z$ locally by
persistence, proving the theorem.

## Algebraic offsets at a change of one in cycle rank

**Theorem.** Let $a$ be any offset with no singleton windows at
$(f(a),a)$. Suppose $c_u=c_a+1$ on an adjacent open interval. Then
both $a$ and $f(a)$ are algebraic, and for some left endpoint $i$ and
right endpoint $j$,
$$
             b_i(f(a),a)+b_j(f(a),a)\in
                     \overline{\mathbb Q}\cap\mathbb R . \tag{7}
$$
This requires neither local minimality nor any restriction on ties or
multiplicities. The labels in (7) can agree.

Shorten the interval so that the list of positive labels is unchanged.
Use the single determinant function $B^+$ given by the constant rank
on this interval, and use $B^-=B_{x_a}$ and a cutoff $M'$ at $x_a$.
Choose offsets $u$ in the interval tending to $a$. For each $u$ choose
generic finite approximations of $x_u$ of rank $c_a+1$ as above. On
these approximations $B^+=D$ locally, while $B^-$ uses a fixed positive
erosion of rank $c_a$. Consequently
$$
                 B^+-B^-=H_{M'}-A_{x_a}
$$
on the approximations and by continuity at $x_u$ and $x_a$. At $x_a$
both $H_{M'}$ and $A_{x_a}$ vanish.

The coordinate derivatives of $B^+-B^-$ on the approximations are
nonnegative integers by (2) and the erosion comparison. The derivative in
direction $\mathbf1$ is two by the rank difference. Horizontal translation
invariance makes the sums on each side equal. Hence one left and one
right coefficient are one and the rest vanish. The negative coefficients
of $A_{x_a}$ include this pair plus at least one further mark on each
side, by (2) and (5) at cutoff $M'$. The functions $B^+-B^-$ and $A_{x_a}$
each have a fixed finite list of affine formulas. First pass to
subsequences of approximations at each $u$, then to a subsequence of
offsets, so that the same two formulas hold at the selected $x_u$ by
continuity. They hold at $x_a$ as well, where both vanish. This proves
(7).

Let $\gamma$ be the sum in (7) and write $b_i(u)=b_i(f(u),u)$ for
this argument. At the selected thresholds the extra width satisfies
$$
    (B^+-B^-)(x_u)=b_i(u)+b_j(u)-\gamma>0 .
$$
Indeed for each fixed $u$ choose $\delta>0$ such that $c_a+1$
independent cycles survive erosion of $x_u$ by $2\delta$. On sufficiently
close approximations, erosion by $\delta$ preserves that rank. Thus
every positive discarded width exceeds $2\delta$ by the erosion rule.
Since $B^-$ counts only $c_a$ of these widths, the difference is at
least $2\delta$ at $x_u$ by continuity.

Suppose $f(a)$ is transcendental. Then $a$ is transcendental too, since
the sum in (7) increases strictly with radius at fixed offset and is
semialgebraic over the real algebraic numbers for algebraic offset.
Group together labels with the same $h_i$. By the
[square-class argument](interval-closed-cycles.md#when-two-endpoint-coordinates-differ-by-an-algebraic-number),
an algebraic width or an algebraic sum of two distinct widths makes the
other widths independent modulo the span of the selected ones and the
algebraic numbers. This part of that argument uses just the radical
identities and transcendence of the offset.

Consequently the selected affine formula of $A_{x_a}$, which gives a
positive relation at $x_a$, can use only the heights of $i,j$. If
$h_i\ne h_j$ its total multiplicities on these two heights must be equal.
Otherwise the relation and (7) make both widths algebraic, and subtraction
of their squares makes $a$ algebraic. Write $m'$ for the sum on each
side in the selected formula, so $m'\ge2$. When $h_i=h_j$ the one
height has total multiplicity $2m'$. In either case, on the selected
symmetric disk windows we obtain
$$
               A_{x_a}(x_u)=-m'(b_i(u)+b_j(u)-\gamma).
$$
But then
$$
   H_{M'}(x_u)= A_{x_a}(x_u)+(B^+-B^-)(x_u)
              =-(m'-1)(b_i(u)+b_j(u)-\gamma)<0 ,
$$
an impossibility. Hence $f(a)$ is algebraic. Now (7) makes $a$
algebraic by strict concavity of the sum at fixed radius and
semialgebraicity over the real algebraic numbers.

### Application when $m(z)=P+2$

Return to a local minimum $z$ with $f(z)$ transcendental. Assume no
two distinct indexed endpoint positions at $x_z$ differ by a real
algebraic number, and take $P$ from the diagram at $x_z$. Its finite
tests are stable, so (5) gives $h_M\ge P$ throughout the nearby generic
finite systems for a cutoff $M$ at $x_z$. The function $A_{x_z}$ has
one affine formula there. Applying $m(z)=h_M+k-c_z$ along the generic
finite approximations of each $x_u$ gives
$$
                         c_u-c_z\le m(z)-P .
$$
Thus if $m(z)=P+2$, the only possibilities on a short descending side
are $1$ and $2$ for the excess $c_u-c_z$, and both occur arbitrarily
close to $z$. The excess is lower semicontinuous by persistence. Hence
the value $2$ occurs on open intervals whose endpoints of value $1$
accumulate at $z$. Every such endpoint $a$ and its threshold $f(a)$
are algebraic by the theorem.

The pair in (7) can in this case be taken among marks of the original
formula at $x_z$. Indeed the erosion for $B^-$ at $x_a$ can be smaller
than that for $B_{x_z}$. Thus on the generic finite approximations in
the proof, each coordinate derivative satisfies
$$
   0\le\partial(B^+-B^-)
     \le\partial(D-B_{x_z})
     =\partial H_M-\partial A_{x_z}\le-\partial A_{x_z}.
$$
The argument allows these interval endpoints to accumulate with
changing algebraic constants in (7). It does not imply algebraicity
of their limit.
