# Cycle rank and critical interval windows

Authors: Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

This note gives a mathematical proof outside Lean. The underlying interval
graph, uniform component bound, and reciprocal-size integral are described in
[Critical windows for finite translation graphs](interval-slices.md). The new
ingredients are independence of the signed counts of a family of fundamental
cycles and a formula for their total translation width using polynomial minors.

## Statement

Fix a finite directed multigraph of labels, with an algebraic real shift
`s_e` on each edge type `e: u → v`. An occurrence at source coordinate `x`
joins `(u,x)` to `(v,x+s_e)`. Either direction of traversal is allowed. Fix
real algebraic heights $h_i$. At parameters $(r,y)$ with $r\ge 0$, impose the
window
$$
[-B_i(r,y), B_i(r,y)],\qquad B_i(r,y)=\sqrt{r^2-(y+h_i)^2}
$$
on label $i$, with an empty window when $|y+h_i|>r$. Erosion by $t\ge 0$
removes length $t$ from either end and drops windows whose resulting lower
endpoint exceeds the upper endpoint.

Assume the following.

1. At $(r_*,y_*)$ there is an infinite component.
2. For every $0\le r<r_*$ and every $y$, all components are finite.

A simple cycle of occurrences has **positive translation width** if the
interval of translations placing the entire cycle in the windows has positive
length. The signed count $q$ of a cycle is its vector of net traversals by edge
type. Define
$$
d=\dim_{\mathbb Q}\bigl\{q\in\mathbb Q^E \mid
\partial q=0,\ \sum_{e\in E}q_e s_e=0\bigr\},
$$
where $\partial$ is incidence in the finite label graph. Let $c$ be the rational
dimension of the span of the signed counts of positive-width cycles at
$(r_*,y_*)$. Each such count belongs to this kernel.

**Theorem.** If $d-c\le 1$, then $r_*$ is algebraic over $\mathbb Q$.

We may remove the labels with empty or singleton critical windows. An
injective ray exists by local finiteness and has a tail avoiding those labels,
since each singleton contains just one vertex. Their removal preserves $c$
because no positive-width cycle visits such a label, and can only decrease
$d$. Thus we assume every label has positive critical width. In an
application based on a given ray, one can also first discard every label
that occurs only finitely often on that ray and apply the theorem with $d$
and $c$ computed in the resulting graph.

## The reciprocal-size integral

For general fixed label intervals $[A_i,B_i]$, write $[a_e,b_e]$ for the
interval of source coordinates of occurrences of $e: u\to v$, where
$$
a_e=\max(A_u,A_v-s_e),\qquad b_e=\min(B_u,B_v-s_e).
$$
The interval is empty if $a_e>b_e$. Let $V$ be the sum of the label-window
lengths and $E_0$ the sum of the occurrence-interval lengths. Write $\chi$ for
the integral over the label windows of the reciprocal of component size,
using zero on infinite components. For $M\ge 1$, write $\chi_M$ for the same
integral restricted to components of size at most $M$. Then
$$
0\le \chi-\chi_M\le V/(M+1).
$$

Near any fixed parameters with continuous label endpoints, each $\chi_M$ is
continuous. At a root $(i,x)$ explore all paths of at most $M$ edges. If at
most $M$ distinct vertices are reached, they form the whole component. A
shortest path to any vertex outside this ball would contain $M+1$ vertices
within it. Otherwise the root contributes zero. The test therefore uses
finitely many translated windows for each root label. Outside the finitely
many endpoint coordinates at the limiting parameters, the test stabilizes
as the endpoints converge. The integrand is bounded by $1$ and all windows
remain in a fixed bounded interval near the limit. Dominated convergence
proves continuity, and the tail bound proves continuity of $\chi$ as well.
If the endpoints are semialgebraic over the real algebraic numbers, so is
$\chi_M$. To see this, sort the finitely many endpoints for each root label
and sum the lengths between consecutive endpoints, weighted by the rational
value of the test on each open cell. Ties have measure zero.

At the critical windows, the finite components have a uniform size bound
$M$ by the fixed-window argument in [interval-slices.md](interval-slices.md#finite-components-at-fixed-windows).
In particular $\chi=\chi_M$ there. An infinite component has an injective
ray and there are only finitely many endpoint vertices. Choose a subpath of
the ray with more than $M$ vertices after its last endpoint visit. Its vertex
tests are strict. This path persists for an open interval of translations
and for parameters near $(r_*,y_*)$. At all nearby subcritical parameters,
each such root has finite component size greater than $M$. Consequently
$\chi-\chi_M>0$ there.

## Fundamental cycles in a uniformly finite graph

Assume that all components of a fixed interval graph are finite. Their
sizes are uniformly bounded. Order the occurrences in each component by
decreasing upper clearance $b_e-x$, with a fixed order of types for ties.
An occurrence is **discarded** if its endpoints are joined by earlier
occurrences. The other occurrences form a spanning tree in each component.
If $D$ is the sum of the measures of discarded occurrences, the forest
integral gives
$$
\chi=V-E_0+D.
$$
For the mass-transport proof, assign each vertex $1$ minus the number of
kept occurrences oriented out of it, and distribute this value uniformly
over its component. The total assigned value in each component is $1$.
Uniform boundedness and finite degree mean that only finitely many label
and offset pairs enter the transport. Changing variables by each offset
preserves the integrals of the amounts sent and received.
[Forest integral in Lean](../../TDCSG/CriticalRadius/IntervalTransport.lean)

For a type $e$, normalize its occurrence in a fundamental cycle to have
source coordinate $0$. An earlier path joining its endpoints uses oriented
occurrences of the form $(f,\delta)$, with $\delta$ a sum of signed shifts.
For every earlier occurrence $(f,\delta)$, the clearance comparison gives
$b_f-\delta\ge b_e$. If equality holds, $f$ precedes $e$ in the type order.
The feasibility interval when translating the cycle by $x$ is
$$
[L,b_e],\qquad L=\max_{(f,\delta)\ \mathrm{in\ the\ cycle}}(a_f-\delta).
$$
The maximum includes $(e,0)$. A loop of occurrences uses the path of length
zero.
For each type, consider all simple earlier paths with nonempty feasibility
interval. There are finitely many normalized paths because their length
is bounded by the component size bound. If the set is nonempty, choose
one minimizing $L$, and call the resulting cycle $W_e$. The union of all
discarded occurrences of type $e$ is precisely $[L,b_e]$. Every discarded
occurrence has a simple earlier path, and $W_e$ is active as an earlier
witness everywhere on that interval. Write $w_e=b_e-L$ for its width and
put $w_e=0$ if no such path exists. Call the types with $w_e>0$ **positive
discarded types**. Then $D=\sum_e w_e$.

Under erosion by $t$, the earlier-order comparisons are unchanged since
every occurrence upper endpoint decreases by $t$. An earlier witness
with original feasibility interval $[L,b_e]$ has eroded interval
$[L+t,b_e-t]$. Thus its width becomes $\max(w_e-2t,0)$ when it was maximal
for that type, and the positive discarded types after erosion are exactly
those with $w_e>2t$. These assertions compare two uniformly finite systems.
They also compare two positive erosions of the critical system, where the
un-eroded components may be infinite.

Call a root generic if its component contains no window endpoint. The
excluded roots form a finite set, the union of the finitely many finite
components containing endpoints. In a generic component every discarded
occurrence is of a positive discarded type. Indeed, a singleton discarded
interval is the upper endpoint $b_e$, where at least one incident vertex is
at its label upper endpoint. For each discarded occurrence
insert the translate of its $W_e$, oriented with coefficient $+1$ on that
occurrence. These translates are a basis for the component circulations
over $\mathbb R$. Each witness has a unique last occurrence, namely its
discarded occurrence. Eliminate last discarded occurrences in reverse order.
What remains is supported on the spanning tree, where conservation forces
it to be zero. The same last-occurrence argument proves uniqueness. A
positive-width simple cycle may be placed in its translation interval at a
generic root, so its signed count lies in the span of the counts of the
$W_e$.

## Independence of signed counts

The signed counts of the $W_e$ for positive discarded types are linearly
independent. Their span is therefore of dimension equal to the number of
positive discarded types, which is at most $d$. The proof below uses real
coefficients. Since the signed counts are integer vectors, rational and
real independence are equivalent.

Use clearance as the occurrence coordinate. Write $t=b_e-x$ at the
distinguished occurrence of $W_e$ and $s=b_f-(x+\delta)$ at an occurrence
$(f,\delta)$ in that witness. Then
$$
s=t+\Delta_{fe,\delta},\qquad
\Delta_{fe,\delta}=b_f-b_e-\delta\ge 0.
$$
Write $p_{fe,\delta}$ for the signed coefficient of that occurrence in $W_e$.
Let $P_0$ be the matrix of just the zero-delay coefficients, with rows and
columns restricted to the positive discarded types. It is upper triangular
in the fixed type order, with diagonal $1$. The only zero increment in the
same type is the distinguished occurrence. Other zero increments use
strictly earlier types.

Suppose that $\sum_e\alpha_e q(W_e)=0$. Place each $W_e$ at a clearance $t_e$
in the interior of its discarded interval in clearance coordinates. On
row $f$ form the signed atomic measure
$$
\nu_f=\sum_{e,\delta}\alpha_ep_{fe,\delta}\,
\delta_{t_e+\Delta_{fe,\delta}},
$$
where $\delta_u$ denotes unit mass at $u$. The count relation says that
every $\nu_f$ has total mass zero. Its primitive
$F_f(s)=\nu_f(({-\infty},s])$ is bounded and compactly supported inside the
available clearance interval for type $f$. Interpreted as an occurrence flow,
$F$ satisfies conservation at each vertex. Indeed, in source coordinates
each atom at $x_0$ contributes its signed weight times $1_{x\le x_0}$.
For an incoming edge at vertex coordinate $x$, the occurrence is read at
$x-s_f$, so its resulting indicator is $1_{x\le x_0+s_f}$. Thus all atoms with
a common incident vertex give a common half-line indicator there, and their
signed weights cancel by conservation of the original atomic flow.

For generic components, decompose $F$ in the fundamental-cycle basis.
Let $Y_e(t)$ be the coefficient of the translate of $W_e$ at distinguished
clearance $t$, extended by zero outside generic discarded occurrences.
These functions are bounded, measurable, and compactly supported.
For a root at the distinguished occurrence, all vertices and occurrences
in its component are among finitely many label and offset possibilities
by the uniform component bound. The resulting component and discard
tests are finite interval tests. For each possible component pattern the
reverse elimination uses a fixed finite linear combination of translated
values of $F$. This gives measurability and uniform boundedness. The discarded
intervals bound the supports. Since generic clearances have full measure,
the reconstruction holds for almost every $s$ on every row,
$$
F_f(s)=\sum_{e,\delta} p_{fe,\delta}Y_e(s-\Delta_{fe,\delta}).
$$

On the other hand the definition of the primitive gives the same
reconstruction with coefficient functions $T_e(t)=\alpha_e1_{t\ge t_e}$.
Write $G_e=Y_e-T_e$. Then $G$ is supported in a half-line bounded below,
and the difference of the two reconstructions is zero. Let $\eta>0$ be the
least positive delay among the $\Delta_{fe,\delta}$, or any positive number
if there are no positive delays. Restrict the zero reconstruction to the
rows of the positive discarded types. Its zero-delay term is $P_0G(s)$.
If $G$ vanishes almost everywhere on $(-\infty,u)$, all the positive-delay
terms vanish almost everywhere on $(-\infty,u+\eta)$ by translation. The
invertibility of $P_0$ then makes $G$ vanish almost everywhere on that
larger interval. Start with a lower support bound and iterate to conclude
$G=0$ almost everywhere. Each $Y_e$ is compactly supported, while $T_e$
has the constant value $\alpha_e$ on its upper tail. Thus $\alpha_e=0$.

One can alternatively transform the two reconstructions by the bilateral
Laplace transform $\widehat F(z)=\int e^{-zs}F(s)\,ds$. It gives, for real $z>0$,
$$
P(z)\widehat Y(z)=\widehat F(z)
=P(z)\bigl(\alpha_e e^{-zt_e}/z\bigr)_e.
$$
Here $P_{fe}(z)=\sum_\delta p_{fe,\delta}e^{-z\Delta_{fe,\delta}}$. Its
submatrix on the positive discarded types tends to $P_0$ as real $z$ tends
to infinity. For large real $z$ cancel $P(z)$ to get
$z\widehat Y_e(z)=\alpha_e e^{-zt_e}$. Both sides extend to entire functions
because $Y_e$ has compact support. Equality extends to $z=0$ and forces
$\alpha_e=0$ for each $e$.

## A fixed module and its width

The independence just proved counts positive discarded types. To track
their total width while the types change, use finitely supported
circulations in the unrestricted graph of occurrences with coordinates in
the additive group $\Gamma$ generated by the shifts. Identify the edge-type
module with $\mathbb R[\Gamma]^E$, where
$X^\delta$ denotes an occurrence at offset $\delta$. Translation by a group
element multiplies by the corresponding monomial. A normalized cycle
$W_e$ gives a column with entries $\sum_\delta p_{fe,\delta}X^\delta$. The
unrestricted graph is independent of the windows. For fixed uniformly
finite windows define $\mathcal M$ as the submodule generated by the columns
of all positive-width simple cycles, each normalized at one occurrence.

The columns of the $W_e$ form a free basis of $\mathcal M$. For spanning,
place a positive-width cycle generically, expand in its component basis
and translate back. The translations between the normalized cycles have
offsets in $\Gamma$ because all vertices of the component have coordinates
in the same coset of $\Gamma$. For independence, totally order all
unrestricted occurrences by the same clearances and type order. Even when
this order is infinite, a finite set of occurrences has a last element.
In any nontrivial finite linear combination of monomial translates of
$W_e$, the last distinguished occurrence belongs to exactly one term
after collecting duplicate monomials, and no other term can contain it.
Its coefficient survives.

On any connected set of uniformly finite parameters with continuous
endpoints where the signed count rank is a constant $k$, $\mathcal M$
is constant. Fix one parameter and choose $k$ count-independent cycles
there. They survive some fixed erosion by $2\varepsilon>0$, even at all
nearby parameters. The eroded rank is at least $k$ and at most the
un-eroded rank $k$. Hence there are $k$ positive discarded types both
before and after erosion, so each of their un-eroded widths exceeds
$4\varepsilon$. Shrink the neighborhood until every occurrence endpoint
changes by less than $\varepsilon$. Every fundamental cycle chosen at a
nearby parameter then has positive width at the original parameter, since
the two endpoints of its translation interval can each move by at most
$\varepsilon$. This gives inclusion into the original module. The original
finite basis also has positive widths throughout some neighborhood,
giving the reverse inclusion. Local constancy implies constancy on the
connected set. This proof uses continuous endpoint functions even for
types whose occurrence interval may be empty.

For a normalized column of a fundamental cycle write
$$
R_e=\max_{(f,\delta)}(\delta-b_f),\qquad
L_e=\max_{(f,\delta)}(a_f-\delta).
$$
The translation interval is $[L_e,-R_e]$, and $D=-\sum_e R_e-\sum_e L_e$.
The **right pivot** is the occurrence attaining $R_e$ with the latest
type in the fixed tie order, so it is $(e,0)$. Choose a fixed order on
types for left ties as well. The **left pivot** attains $L_e$ with the
latest type in that order. At a given maximum, two occurrences of the
same type have the same coordinate. Among the maximal-width choices
of $W_e$, choose one with earliest possible left pivot type.

With these choices the left pivot types are pairwise distinct. Suppose
two left pivots have type $f$. Place both cycles with their left pivots
at the source coordinate $a_f$, so that their translation intervals in
this placement are $[0,w_e]$ and $[0,w_g]$. Reverse one circulation if
necessary so that subtraction cancels the common occurrence at $a_f$.
Of the two right pivots choose the later one in the clearance order.
It belongs to the cycle of smaller width, or in a tie to the one with
later right pivot type. The other cycle cannot contain this occurrence
because all its occurrences precede it. The difference is a finite signed
circulation with that later pivot still present. Orient occurrences
according to their nonzero signed coefficients and decompose this flow
into simple directed cycles by repeatedly subtracting the minimum flow
along a directed cycle. While an edge remains, conservation implies that
its source is reachable from its target by supported edges. Otherwise the
set reachable from the target would have incoming flow but no outgoing
flow. Thus the process can remove a cycle until the support is empty.
The cycle containing the surviving right
pivot has that same right pivot. Its translation interval still includes
the interval of the original smaller-width cycle because all remaining
occurrences were active throughout that interval. If its width is larger,
maximality fails after normalizing the right pivot to source zero.
Otherwise it has the same width and the same right bound, hence the
same left bound. The only occurrence with the old left pivot type at the
left bound was canceled, and all other possible ties at the left bound
have earlier type. This contradicts the chosen left tie-break.

For any matrix $P$ of a free basis of $\mathcal M$ with $k$ columns,
and with rows indexed by types, put
$$
\begin{aligned}
\mathcal R(P,b)&=\max_{I}\left(\max\deg\det P_I-\sum_{f\in I}b_f\right),\\
\mathcal L(P,a)&=\max_{I}\left(\sum_{f\in I}a_f-\min\deg\det P_I\right).
\end{aligned}
$$
Here $I$ runs over sets of $k$ rows with nonzero determinant, $P_I$ is the
corresponding minor, and degrees are greatest and least exponents in
$\Gamma\subset\mathbb R$. For $k=0$, the empty minor is $1$ and both
values are zero. For the fundamental basis, expanding determinants
shows $\mathcal R(P,b)\le\sum_e R_e$ and
$\mathcal L(P,a)\le\sum_e L_e$, since each term selects one occurrence per
column. To attain equality on the right, take the minor on the distinct
right pivot types. The product of the selected pivot monomials attains
the required degree. Any term with the same degree must attain the
maximum in each column. In each column replacing the pivot by another
maximizing occurrence strictly decreases its type rank in the right tie
order. The sum of the type ranks is fixed because the set of rows is
fixed. Thus only the pivot product attains that degree, and it cannot
cancel. The same argument for the least degree on the minor on distinct
left pivot types gives the equality on the left.

Under change of free basis all maximal minors multiply by the same unit
of $\mathbb R[\Gamma]$, the determinant of the change-of-basis matrix.
A unit is a nonzero real multiple of a monomial. Indeed, greatest and
least exponents are additive under multiplication of nonzero elements,
since the extreme terms of the product have unique pairs of exponents.
A unit and its inverse must therefore both have width zero in their
exponents. The common monomial adds its exponent to $\mathcal R$ and
subtracts it from $\mathcal L$. Hence
$$
D=-\mathcal R(P,b)-\mathcal L(P,a)
$$
for any fixed free basis of the module at these windows. When the module
is constant, choose its basis at a single parameter. The exponents of its
nonzero minors are algebraic, since $\Gamma$ is generated by algebraic
shifts. The formula for $D$ with that fixed matrix defines a semialgebraic
function of arbitrary nearby endpoints, regardless of whether those
endpoints realize the same module. Its equality with the actual
discarded measure has only been shown where the module is the same.

## The critical limit and the rank defect

Let $K$ be the field of real algebraic numbers. We work near
$(r_*,y_*)$ with all label half-widths positive. Choose a sufficiently small
positive rational $\varepsilon$ so that $c$ count-independent critical
cycles survive erosion by $2\varepsilon$. In the case $c=0$ the witness
condition is empty. Take $\varepsilon$ also smaller than half of every
critical half-width. The singly eroded windows at nearby parameters are
contained in the strict un-eroded critical windows by continuity. They
are also contained in the windows of a single configuration $(r_0,y_*)$
with $r_0<r_*$. For this containment choose $r_0$ close enough to $r_*$
that every half-width at $(r_0,y_*)$ is greater than its critical value
minus $\varepsilon/2$, then restrict to an open box with rational bounds
around $(r_*,y_*)$ inside this neighborhood. As all components
at $(r_0,y_*)$ are finite, their uniform size bound also bounds the sizes
in every singly eroded graph of this neighborhood. The positive-width
count rank of the singly eroded graphs is exactly $c$. It is at least
$c$ by persistence of the chosen witnesses and at most $c$ by inclusion
in the critical graph.

Let $D_\varepsilon(r,y)$ be the discarded measure at the singly eroded
windows. It is semialgebraic over $K$ on this neighborhood. Enumerate simple
path templates up to the uniform size bound, test the earlier comparisons
and interval bounds for each template, and take the maximum available
length per type, with zero for no positive length. All offsets in these
tests are algebraic. Define
$$
B(r,y)=D_\varepsilon(r,y)+2\varepsilon c,\qquad
A(r,y)=V(r,y)-E_0(r,y)+B(r,y)-\chi_M(r,y).
$$
Both functions are semialgebraic over $K$. The terms $V,E_0,\chi_M$ here
use the un-eroded windows. For nearby subcritical parameters, $B$ sums
exactly the $c$ discarded widths exceeding $2\varepsilon$. Indeed, the
widths in the singly eroded graph are $\max(w_e-2\varepsilon,0)$, and that
graph has exactly $c$ positive discarded types. Thus when the un-eroded
subcritical rank equals $c$, its entire discarded measure is $B$.

At the critical parameter, for $0<t\le\varepsilon$, every $t$-eroded graph
is contained in a strictly subcritical system, by taking the radius
sufficiently close to $r_*$ at height parameter $y_*$. Its rank equals $c$
by the same inclusions, and each positive discarded type at erosion
$\varepsilon$ remains positive at erosion $t$. There are exactly $c$ such
types in both graphs, so the sets agree. Comparing the two erosions gives
the total discarded measure $D_\varepsilon(r_*,y_*)+2(\varepsilon-t)c$.
Let $t\downarrow0$ in the forest integral. Continuity of $\chi$ gives
$$
\chi_M(r_*,y_*)=\chi(r_*,y_*)=
V(r_*,y_*)-E_0(r_*,y_*)+B(r_*,y_*).
$$
Thus $A(r_*,y_*)=0$.

Suppose $r_*$ is transcendental. There is a continuous arc with parameter
$r$ increasing to $r_*$ from below, approaching $(r_*,y_*)$, with the
following property. Each $K$-semialgebraic predicate true at the critical
point is true along a sufficiently short terminal portion of this arc.
If $y_*$ is transcendental over $K(r_*)$, no nonzero polynomial in
$K[R,Y]$ vanishes at the point. Varying $r$ with $y=y_*$ preserves the
signs of any finite list of polynomials near the point. Otherwise choose
an irreducible polynomial of $y_*$ over $K(r_*)$, transfer it to $K(R)[Y]$
using transcendence, and clear denominators to obtain $F(R,Y)$.
Separability in characteristic zero gives $\partial_Y F(r_*,y_*)\ne0$,
so there is a local implicit branch $y=y(r)$ through the point. If
$G\in K[R,Y]$ vanishes there, the minimal polynomial divides $G$ over
$K(R)[Y]$. After clearing the denominators in this divisibility statement,
$G$ vanishes along the implicit branch near the point. The other
polynomial signs are preserved by continuity. Semialgebraic predicates
are finite Boolean combinations of such signs, which proves the property.

In particular $A=0$ along a terminal portion of the arc. All its graphs
are uniformly finite at each parameter. Their rank is at least $c$
because the singly eroded rank is $c$. If the rank is $c$, then $D=B$,
so $A=\chi-\chi_M>0$ by the strict long path. Hence the rank is larger
than $c$ throughout the terminal portion. For $d=c$ this already
contradicts the rank bound.

For $d=c+1$, the rank is exactly $c+1$ along this connected portion of
the arc. Its module is constant by the fixed-rank lemma. Choose a basis
matrix $P$ from one parameter on the arc and define the function
$$
H(r,y)=V(r,y)-E_0(r,y)-\mathcal R(P,b(r,y))
-\mathcal L(P,a(r,y))-\chi_M(r,y).
$$
It is semialgebraic over $K$ and continuous, including at $(r_*,y_*)$.
The minor extrema use only fixed algebraic exponents and finite maxima.
Along the arc $H=\chi-\chi_M>0$. By continuity of $\chi$ and $\chi_M$,
this expression tends to zero at the critical point. Hence $H=0$ there,
and the arc property forces $H=0$ near its endpoint, a contradiction.
This proves the theorem. For larger defects the argument still forces
rank growth. Constancy of the module on a terminal portion of the arc
in that case remains open.

## An alternative forest proof when the count kernel is zero

If $d=0$, every finite closed walk has zero signed count vector. At fixed
uniformly finite windows this forces the occurrence graph itself to be
a forest. The following argument avoids the Laplace and module steps.

Fix a type $e$ and, for $j\ge0$, give an occurrence of type $f$ at source
$x$ the increment $1_{f=e}x^j$ in its forward direction and the opposite
increment in reverse. For $j=0$ each such edge function has zero period
on every closed walk by the zero-count hypothesis. Suppose the same is
known for degree $j$. On each component choose a root and integrate the
edge function along paths from that root to define a potential on the
vertices. The zero periods ensure independence of the path. Choose the
root by label order followed by coordinate order, and a path by a fixed
order among the finitely many possible path templates. By the uniform
component bound, the potential on each label is piecewise polynomial
on finitely many intervals and is bounded. The formula for each piece
comes from a fixed translated path, selected by finitely many interval
tests. Extend each label potential by zero outside its window and take a
coordinate primitive $Q_i$. For each type $f:u\to v$, the relation on
the occurrence interval is
$$
Q_v(x+s_f)-Q_u(x) =
1_{f=e}\frac{x^{j+1}}{j+1}+K_f
$$
for a constant $K_f$. Indeed the derivative equals $1_{f=e}x^j$ almost
everywhere by the potential equation, and the primitives are absolutely
continuous. Continuity covers the closed endpoints. For a singleton
occurrence interval one can choose the constant to make the equation
true there. Sum around a closed walk. The $Q_i$ terms telescope and
the constants sum to zero by the zero signed counts, giving zero period
at degree $j+1$.

Thus every signed moment of each type vanishes on every closed walk.
In a simple cycle, occurrences of any chosen type have distinct source
coordinates and nonzero coefficients. Polynomials can interpolate an
indicator of any one of these coordinates, which would have nonzero
period. This excludes all simple cycles, including loops and cycles
using parallel occurrences. Therefore $\chi=V-E_0$ in the subcritical
systems. The limit from below gives $V-E_0-\chi_M=0$ at the critical
parameters by continuity and the finite-component bound there. The strict
long path gives $V-E_0-\chi_M>0$ at nearby subcritical parameters. The arc
argument applied to this semialgebraic expression gives the same
contradiction without the rank or module lemmas.

## Application to recurrent signed switch words

For a fixed matching order with finite critical radius, take an injective
critical switch ray. A signed letter records the initial physical centre
and the algebraic displacement, so it determines the terminal centre
as well. Let $p(k)$ count its recurrent length-$k$ blocks, those occurring
infinitely often, and take $k\ge1$. For this fixed $k$, delete the finite
prefix needed to leave only recurrent blocks of lengths $k$ and $k+1$.
Use length-$k$ blocks as labels and length-$(k+1)$ blocks as directed
edges from prefix to suffix. Assign an edge the displacement of its
first letter. The finite graph is strongly connected because each block
appears again after every index. Its rational circulation dimension is
$$
m=p(k+1)-p(k)+1.
$$
Let $J\subset\mathbb C$ be the additive group of cycle displacements, the
image of the integral circulation group under summation of signed edge
displacements. It is finitely generated and torsion-free. Write $\rho$ for
its rational rank. Choose an algebraic path displacement $z_i$ from one
fixed label to each label $i$. At every visit to $i$, the pulled-back
centre belongs to a translate of $z_i+J$ by the initial pulled-back
centre. Subtract the fixed path from the walk prefix to obtain an
integral circulation, which gives the claimed membership.

If $\rho\le2$, then $J$ admits an integer height proper jointly with
planar norm. Choose a height on a basis with kernel of rank at most one.
A bound on height leaves finitely many cosets of the kernel, and
a bound on norm meets each of those cosets in finitely many points.
If $\rho=3$ and $J$ is noncollinear, choose two elements of a group
basis that are real-linearly independent and take the height to be
the remaining integer coordinate. Its kernel is the rank-two lattice
spanned by the independent pair, giving the same properness. In these
cases the existing finite coset cover theorem gives algebraicity.
[Finite coset cover theorem](../../TDCSG/CriticalRadius/LineWalk.lean)

If $J$ is collinear and nonzero, choose an algebraic unit direction $U$
along its line. For label $i$ take $h_i=\operatorname{Im}(z_i/U)$ and let
$y$ be the common height contribution from the initial pulled-back
centre minus the phase. The centers relative to the phase are
$U(x+\mathrm i(y+h_i))$ for the corresponding real coordinates $x$.
For an edge with complex displacement $\Delta_e$, the path to its
source followed by this edge differs from the chosen path to its
target by a circulation. Hence the transverse displacement is
$h_v-h_u$, and the longitudinal shift is $s_e=\operatorname{Re}(\Delta_e/U)$.
Every edge is a legal switch whenever its endpoint tests hold. At any
parameter $y$ it realizes pulled-back centres $U(x+\mathrm i h_i)$ with
phase $-\mathrm i U y$. A projection to switch states has at most
finitely many preimages per state because each label determines its
physical centre and the value of $x$ is unique on that label. An
infinite component would thus give an infinite-range switch walk.
The switch-walk equivalence and criticality imply that all components
are finite for every subcritical $r$ and every $y$. Every recurrent
label is visited infinitely often by the injective ray, so has positive
critical window width. The rational kernel of longitudinal displacement
has dimension $d=m-\rho$, because longitudinal and complex displacement
have the same kernel on circulations.
[Switch-walk equivalence](../../TDCSG/CriticalRadius/SwitchWalk.lean)

If $p(k+1)-p(k)\le2$ at some $k\ge1$, then $m\le3$. The only case outside
the proper-height argument is collinear $\rho=3$, for which $d=0$.
More generally $m\le4$ suffices except when $\rho=4$ and $J$ is noncollinear.
In the remaining collinear cases $\rho\ge3$ gives $d\le1$, so the critical
interval theorem applies regardless of $c$. Existence of an injective
critical ray with this recurrent block complexity at the unresolved
orders remains open.
