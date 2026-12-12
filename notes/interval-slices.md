# Critical windows for finite translation graphs

Authors: Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Lean verifies the [fixed-window bound](../TDCSG/CriticalRadius/IntervalAnchors.lean) and
[persistence of infinite components](../TDCSG/CriticalRadius/IntervalPersistence.lean).
The application to normalized two-disk switches below is a written proof outside Lean.
The [covered interval-walk theorem](interval-walks.md) is a separate Lean result.

## The interval graph

Let $I$ be a finite set of labels, with bounded windows $[a_i,b_i]$.
For each of finitely many edge types $e:u\to v$, choose a real algebraic
shift $d_e$. At parameter $t\ge0$, the vertices of $G_t$ are $(i,x)$
with $x\in[a_i+t,b_i-t]$. Discard any initially empty window and the
edge types incident to its label. An occurrence of $e$ at $x$ joins $(u,x)$
to $(v,x+d_e)$ whenever both vertices are present. Traversal is allowed
in either direction. Each type is listed with one fixed orientation, and
parallel edges and loops are allowed. We use Lebesgue measure in the
coordinate $x$ and sum over the labels.

**Claim.** Suppose there is a $\mathbb Q$-linear map $D:\mathbb R\to\mathbb R$
that vanishes on the real algebraic numbers and satisfies
$D(a_i)=1$ and $D(b_i)=-1$ for every label. If $G_0$ has an infinite
component, some $G_t$ with $t>0$ has an infinite component.

## Finite components at fixed windows

For any fixed closed windows, the sizes of their finite components are
uniformly bounded, even if infinite components are present. The following
argument works with arbitrary fixed shifts. Write the fixed windows as
$[\ell_i,u_i]$ and drop empty ones. Only finitely many components can
contain an endpoint vertex, so bound the sizes of the finite ones among
them directly. This also handles singleton windows.

Let $C$ be a finite component containing no endpoint. List its vertices
and all their potential neighbors in the graph before imposing the
windows. The lists are finite. Translate every vertex of $C$ to the
right by a common amount, stopping at the first time that an included
vertex reaches its upper endpoint or an excluded neighbor below its
window reaches its lower endpoint. All the initial slacks in these tests
are positive. An upper endpoint gives a stopping time even when there are
no excluded neighbors below their windows. Neighbors initially above
their windows stay above.

At the stopping time, use the graph with half-open windows
$(\ell_i,u_i]$. The translated vertices still form a connected set.
All their excluded neighbors are still absent, including any that just
reached a lower endpoint. Thus the translated set is a whole finite
component of this one half-open graph. It contains an upper endpoint or
a vertex adjacent in the unrestricted graph to a lower endpoint, with a
shift from the finite edge list. There are only finitely many candidate
anchor vertices of either kind. The sizes of their finite components in
the half-open graph bound the sizes of the remaining finite components in
the closed graph.

## A spanning forest and its integral

Assume all components of $G_t$ are finite for every $t>0$. The occurrence
of $e:u\to v$ at $x$ is available when
$$
L_e+t\le x\le C_e-t,\qquad
L_e=\max(a_u,a_v-d_e),\quad C_e=\min(b_u,b_v-d_e).
$$
Within each component, order its edge occurrences by decreasing
$C_e-x$, breaking ties by a fixed order of types. An occurrence with
the same type and clearance has the same coordinate, so this is a total
order. Keep an edge if its endpoints are disconnected using all earlier
edges. The kept edges form a spanning tree in each finite component.
Indeed, they cannot form a cycle because the last edge of a proposed
cycle would have been excluded. After processing each edge, its endpoints
are joined by kept edges, as follows by induction through the order. Loops
are always excluded.

For each type $e$, the exclusion criterion for an active occurrence has
the form $x-t\ge c_e$ for a fixed $c_e$, or the type is never excluded
when active. To see this, take a path joining the endpoints using only
earlier edge occurrences. The path specifies each vertex as
$(i,x+\delta)$ and each edge occurrence as $(f,x+\delta_f)$ in its fixed
orientation. All offsets are algebraic sums of shifts. Whether an
occurrence is earlier depends on the comparison of $C_f-\delta_f$ to
$C_e$ and the tie order of types. In particular, every earlier occurrence
satisfies $C_f-\delta_f\ge C_e$. When $e$ is active, the upper tests of
the entire path therefore hold. The lower tests are exactly
$$
x-t\ge \max_{(i,\delta)\ \mathrm{on\ the\ path}}(a_i-\delta).
$$
Include both endpoints in this maximum. The zero-length path for a loop
gives $c_e=L_e$.

For a type with a witness at an active $(x_0,t_0)$ with $t_0>0$, minimize
the displayed maximum over the simple earlier witness paths at that
occurrence. There are finitely many, since its component is finite and
has finite degree. The minimum is a lower endpoint shifted by an algebraic
number. The minimizing path transports to every active occurrence with
$x-t\ge c_e$. If an active occurrence with $x-t<c_e$ had an earlier
witness, shorten that witness to a simple path. It would transport back to
$(x_0,t_0)$ since $c_e\le x_0-t_0$. Its smaller maximum contradicts the
choice of $c_e$. This proves the criterion even if the sizes of finite
components grow without bound as $t$ decreases to zero.

Let $\chi(t)$ for $t>0$ be the sum of vertex-window lengths minus the sum
of the measures of the kept occurrences over all edge types. This equals
the integral over all vertices of the reciprocal of component size,
extended by zero outside the windows. For a vertex $v$, assign the value
$g(v)=1$ minus the number of kept occurrences whose chosen orientation
starts at $v$. The sum of $g$ in each class is $1$ by the tree formula.
To justify the integral identity, let $v$ send $g(v)/|C(v)|$ to each
$w\in C(v)$, including itself, where $C(v)$ denotes its component.
The total sent from a vertex is $g(v)$ and the total received is
$1/|C(v)|$. For this fixed $t$ there is a uniform bound on the sizes
of the finite components. Reachability within a component is thus
witnessed by paths of uniformly bounded length. Only finitely many
target label and offset pairs can receive from each source label. For
each such pair, changing variables by the corresponding translation
preserves Lebesgue measure and gives equal integrals of the amount sent
and received. The membership and size tests are finite combinations of
interval tests. The kept-occurrence tests are intervals by the exclusion
criterion. Thus these bounded functions are measurable and the sum of
the changes of variables is finite.

For small $t>0$, $\chi(t)$ is affine of the form $A+tD(A)$. Indeed,
vertex-window lengths and kept-edge lengths are lengths of intervals
formed by comparing lower bounds $a_i+t$ plus algebraic offsets and
upper bounds $b_i-t$ plus algebraic offsets. An edge with an exclusion
threshold has the additional strict upper bound $x<c_e+t$ for keeping
it. At $t=0$ its intercept is a lower endpoint plus an algebraic offset,
so its slope is $D(c_e)=1$. All these intercepts have slopes given by
$D$. Equal intercepts have equal slopes, so their order stabilizes near
zero. Each length there is zero or a difference of two affine bounds,
and taking the finite signed sum gives the stated form.

## The limit at zero

For a positive integer $M$, let $\chi_M(t)$ integrate the reciprocal of
component size over just the vertices in components of size at most $M$,
using zero elsewhere. This definition includes $t=0$. For a given root,
explore paths with at most $M$ edges. If this ball contains at most $M$
vertices, it is the whole component, since any path to a vertex outside
the ball would supply $M+1$ distinct vertices inside the ball along a
shortest path. Otherwise the root contributes zero. For each root label
this test uses finitely many translated windows, with algebraic offsets
given by the possible paths. Their endpoints partition the root
coordinate into intervals on which the test is constant. The values are
zero or reciprocals of positive integers. Endpoint coordinates have the
same intercept and slope rule as above. The ordering is stable on a
right neighborhood of zero, including zero, with coincident intercepts
having the same slope. Singleton cells have measure zero. Consequently
$$
\chi_M(t)=A_M+tD(A_M),\qquad A_M=\chi_M(0)
$$
there, by $\mathbb Q$-linearity of $D$ and the rational weights.

For $t>0$, the discarded integral satisfies
$$
0\le\chi(t)-\chi_M(t)\le
\frac{\sum_i(b_i-a_i)}{M+1}.
$$
The finite components of $G_0$ have uniformly bounded size by the
fixed-window argument, so $A_M$ is constant for all sufficiently large
$M$. First let $t$ decrease to zero in the displayed inequality for each
fixed $M$, then let $M$ increase. This gives $A=A_M$ for every sufficiently
large $M$. For any one such $M$, the two affine functions have the same
intercept and slope. Thus for small $t>0$ the vertices in components of
size greater than $M$ have measure zero, since their reciprocal sizes
are positive and measurable.

An infinite component of $G_0$ contains finite simple paths with more
than $M$ vertices, since the degree is bounded and hence every ball of
finite graph radius is finite. The coordinates along such a path differ
by algebraic shifts. The path cannot hit both a lower endpoint $a_i$
and an upper endpoint $b_j$. The difference would be algebraic but would
have image $2$ under $D$ in the order $a_i-b_j$. Translate the path
slightly right if it touches a lower endpoint, slightly left if it
touches an upper endpoint, and leave it in place if all tests are strict.
Finiteness gives a shift making all tests strict simultaneously. The
resulting path persists for an open interval of starting coordinates
and all sufficiently small $t>0$. This gives a set of positive measure
in components of size greater than $M$, proving the claim by contradiction.

## Application to normalized two-disk switches

Use normalized switch positions $z=(p-a)/2$ with pulled-back centre
$a$, phase $p$, and physical disk centre $c\in\{-1,1\}$. For matching
orders $n>0$, each switch has one of finitely many algebraic increments
$q^{-k}(c-c')/2$, where $q=\exp(-2\pi i/n)$ and $c'$ is the next physical
centre. The active positions satisfy $|z|\le R$ with $R=r_c(n)/2$.
An infinite-range switch walk is equivalent to an infinite group at
the corresponding physical radius.
[Normalized switch coordinates](strip-persistence.md#the-coset-walk) ·
[Lean switch-walk equivalence](../TDCSG/CriticalRadius/SwitchWalk.lean)

Suppose an infinite-range walk at the critical radius lies on finitely
many parallel lines of algebraic direction, with algebraic signed
perpendicular offsets $h_i$ from the origin in the normalized coordinates.
A label records the line and the physical disk sign. Choose an algebraic
unit direction $\lambda$ so a vertex on the line has
$z=\lambda(x+ih_i)$. Keep the transitions between labels for which the
transverse component of the switch increment matches the line offsets.
The longitudinal component is algebraic and gives $d_e$. The activity
windows have endpoints
$$
a_i=-\sqrt{R^2-h_i^2},\qquad b_i=\sqrt{R^2-h_i^2}.
$$
Discard lines disjoint from the closed disk. At a transcendental $R$
the remaining lines satisfy $|h_i|<R$. The initial walk lies in $G_0$.
For $0<t<\min_i b_i$, the shrunken windows all lie in the disk of
radius
$$
R_t=\max_i\sqrt{h_i^2+(b_i-t)^2}<R.
$$
An infinite component in such a shrunken graph gives an infinite-range
switch walk since the graph has finite degree and only finitely many
labels over each normalized position. By monotonicity in $t$, any
infinite component at positive $t$ also gives one at a small positive $t$.
This would give an infinite group at physical radius $2R_t<r_c(n)$.

To construct $D$ when $R$ is transcendental, write $s=R^2$, let $K$ be
the field of real algebraic numbers, and take the distinct $\eta=h_i^2$.
The numbers $\sqrt{s-\eta}$ are linearly independent over $\mathbb Q$
modulo $K$. In fact, extend $s$ to a transcendence basis of $\mathbb R$
over $K$. Taking the derivative in $s$ on the field of rational functions
of the basis extends to a derivation on $\mathbb R$. The extension uses
separability in characteristic zero. Differentiating a minimal
polynomial determines the derivative of an algebraic element by division
by the nonzero derivative of the polynomial at that element.

If $\sum_\eta q_\eta\sqrt{s-\eta}\in K$ with rational $q_\eta$, differentiate
$j$ times for $j=1,\ldots,m$, where $m$ counts the distinct $\eta$.
After dividing each row by the common nonzero differentiation coefficient,
the resulting equations are
$$
\sum_\eta q_\eta\sqrt{s-\eta}\left(\frac1{s-\eta}\right)^j=0.
$$
The coefficient matrix for $q_\eta\sqrt{s-\eta}$ is a Vandermonde matrix
with each column multiplied by its distinct nonzero value $1/(s-\eta)$.
It is invertible, so each $q_\eta$ is zero. By extending a rational
basis in $\mathbb R/K$, choose $D$ to send each distinct
$\sqrt{s-\eta}$ to $-1$ and to vanish on $K$. This gives the required
images of both endpoints. The claim would then contradict criticality,
giving algebraicity under the stated finite-line hypothesis.

The same application works with finitely many nonparallel lines
having algebraic directions and offsets. For a fixed pair of nonparallel
lines and a fixed switch increment, translating the first line by the
increment meets the second at at most one point. There are only finitely
many such crossing steps, with finitely many physical signs. An
infinite-range walk gives an injective walk in the graph of covered
switch states by finite branching. For each vertex of this injective
walk, choose any containing line, including at an intersection. Only
finitely many steps can change the direction class of the chosen line,
so a tail uses a single parallel family. Algebraicity for general critical walks would still require a
way to produce a covered walk of this kind or a different argument.
