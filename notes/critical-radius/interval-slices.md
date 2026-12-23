# Critical windows for finite translation graphs

Authors: Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

An algebraic slice walk is a switch walk with infinite range on finitely many
parallel lines, with an algebraic direction and algebraic signed offsets
relative to its phase. For matching rotation orders, Lean proves that such a
walk exists at some radius exactly when $n=5$ or $n\ge7$. If one exists at
$r_c(n)$, then $r_c(n)$ is algebraic.
[Order classification](../../TDCSG/CriticalRadius/SliceOrders.lean) ·
[Critical-radius implication](../../TDCSG/CriticalRadius/AlgebraicLines.lean)

## Which orders have a walk?

| Matching order $n$ | Lean result for algebraic slice walks |
| --- | --- |
| $0,1,2,3,4,6$ | No radius admits one. |
| $5,8,10,12$ | A walk exists exactly at the radii $r\ge r_c(n)$. |
| $7$ | A walk exists at radius $1.623576492$ and every larger radius. Existence at $r_c(7)$ is open. |
| $9,11$ and $n\ge13$ | Radius $29$ works, as does every larger radius. Existence at $r_c(n)$ is open. |

Every such witness gives an infinite group and hence an upper bound for
$r_c(n)$. An algebraic slice walk stays
valid when the radius increases because each switch has the same displacement
and its activity condition is a closed disk test. The uniform radius $29$
witness works for every $n\ge7$, including orders with better bounds in
the table. The order-seven witness gives $r_c(7)\le 1.623576492$. Both the
exact value and its algebraicity remain open.
[Witness monotonicity and implication for the group](../../TDCSG/CriticalRadius/AlgebraicLines.lean) ·
[Order theorems](../../TDCSG/CriticalRadius/SliceOrders.lean) ·
[Order-seven close pair](../order-seven/seven-close-pair.md)

At $1.623576492$, order seven also admits a dense coset walk. Its
pulled-back centre closure has nonempty interior, which rules out
a finite line cover. The two walks give an open segment of
infinite-orbit seeds and an open ball of infinite-orbit seeds,
respectively. At the quartic orders only the slice criterion among
these two kinds of walk can apply.
[Dense coset walks and their relation to slice walks](dense-coset-walks.md#algebraic-slice-walks)

## How to construct a witness

An equivalent criterion is a chord $P+tU$ in the physical plane, with
algebraic seed $P$ and nonzero algebraic direction $U$, and a finite list
of rotation words. Starting at $t=0$, the words must give successive
returns that reach infinitely many parameters on the chord. A wrapped
translation by $0<\delta<L$ on a half-open interval of length $L$ containing
$0$ suffices when $\delta/L$ is irrational and both branches can be
performed by the return words.
Because the words have bounded length, their intermediate points lie on
finitely many rotated or translated copies of the original line, all
with algebraic anchors and directions. That line cover gives an
infinite restricted orbit, and the parallel-tail argument below produces
an algebraic slice walk.
[Chord reachability](../../TDCSG/CriticalRadius/ChordReach.lean) ·
[Restricted orbits](../../TDCSG/CriticalRadius/RestrictedLines.lean) ·
[Algebraic slice witness](../../TDCSG/CriticalRadius/AlgebraicLines.lean)

An infinite algebraic slice walk gives an open interval of starting
coordinates on one label from which an injective walk returns to that
label with uniformly bounded gaps. Each active edge is implemented by
turning about one centre and undoing the same turn about the other centre.
Concatenations up to the gap bound give a single finite list of return
words for every seed in the interval. A rational coordinate inside the
interval gives an algebraic seed and places the zero parameter in the
interval. Every seed on the resulting segment has an infinite orbit at
the given radius.
[Bounded returns](../../TDCSG/CriticalRadius/IntervalReturns.lean) ·
[Chord equivalence and segment theorem](../../TDCSG/CriticalRadius/SliceChord.lean)

At orders $5$ and $10$ the critical-radius chord passes through the origin.
At orders $8$ and $12$ the chord uses the algebraic seed from the respective
upper-bound certificate. The order-eight direction can be taken to be $i$.
The uniform radius $29$ construction uses the origin and direction
$2(1-q)$, where $q=\exp(-2\pi i/n)$ is the clockwise turn.
[Critical-radius chord examples](../../TDCSG/CriticalRadius/QuarticReturns.lean) ·
[Uniform chord construction](../../TDCSG/CriticalRadius/Nonempty.lean) ·
[Algebraic chord parameters](../../TDCSG/CriticalRadius/SliceOrders.lean)

## The interval graph

Let $I$ be a finite set of labels, with bounded windows $[a_i,b_i]$.
For each of finitely many edge types $e:u\to v$, choose a real algebraic
shift $d_e$. At parameter $t\ge0$, the vertices of $G_t$ are $(i,x)$
with $x\in[a_i+t,b_i-t]$. Discard any initially empty window and the
edge types incident to its label. An occurrence of $e$ at $x$ joins $(u,x)$
to $(v,x+d_e)$ whenever both vertices are present. Traversal is allowed
in either direction. Each type is listed with one fixed orientation, and
parallel edges and loops are allowed. Integrals use Lebesgue measure in
the coordinate $x$, summed over the labels.
[Interval system definitions](../../TDCSG/CriticalRadius/IntervalSystem.lean)

**Claim.** Suppose there is a $\mathbb Q$-linear map $D:\mathbb R\to\mathbb R$
that vanishes on the real algebraic numbers and satisfies
$D(a_i)=1$ and $D(b_i)=-1$ for every label. If $G_0$ has an infinite
component, some $G_t$ with $t>0$ has an infinite component.
Lean proves this as `IntervalSystem.exists_pos_infinite_component`.
[Persistence theorem](../../TDCSG/CriticalRadius/IntervalPersistence.lean)

The [covered interval-walk theorem](interval-walks.md) gives a separate
criterion using chains along an interval.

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
[Uniform bound `exists_uniform_bound_finite_components`](../../TDCSG/CriticalRadius/IntervalAnchors.lean)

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
[Spanning forest count](../../TDCSG/CriticalRadius/IntervalForest.lean) ·
[Kept-edge cutoff](../../TDCSG/CriticalRadius/IntervalCutoff.lean)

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
[Mass transport identity](../../TDCSG/CriticalRadius/IntervalTransport.lean)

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
[Moving integral rule](../../TDCSG/ForMathlib/MovingIntervals.lean) ·
[Forest tally](../../TDCSG/CriticalRadius/IntervalWeights.lean)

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
[Finite activity tests](../../TDCSG/CriticalRadius/IntervalShape.lean) ·
[Truncated reciprocal weight](../../TDCSG/CriticalRadius/IntervalWeights.lean)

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
[Stabilization of the integral](../../TDCSG/CriticalRadius/IntervalLimit.lean)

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
Lean preserves the activity pattern of the whole finite test at the chosen
root on an open interval after shrinking, which guarantees the same
lower bound on component size.
[Persistence from finite activity tests](../../TDCSG/CriticalRadius/IntervalPersistence.lean)

## Application to normalized two-disk switches

At matching order $n>0$, let $a_i$ be the pulled-back centre at step $i$,
$p$ be the phase, and $c_i\in\{-1,1\}$ be the physical disk centre. In the
coordinates used by Lean, a unit direction $V$ gives
$$
x_i+i h_i=\frac{a_i-p}{V},\qquad x_i^2+h_i^2\le r^2 .
$$
Here $r$ is the physical radius. The alternative convention $z=(p-a_i)/2$
used in the coset-walk notes changes the sign and halves all distances,
including the radius. The switch relation with $q=\exp(-2\pi i/n)$ gives
$$
a_{i+1}-a_i=q^{-k_i}(c_{i+1}-c_i).
$$
The set of possible displacements is finite and algebraic. An infinite-range
switch walk is equivalent to an infinite group at the same physical radius.
[Coset-walk coordinates](strip-persistence.md#the-coset-walk) ·
[Switch-walk equivalence](../../TDCSG/CriticalRadius/SwitchWalk.lean)

Let $r=r_c(n)$ and suppose the walk has an algebraic $V$ and finitely many
heights $h_i$. A label records a height and a physical centre. Each edge
type records two labels and a displacement observed along the walk. The
recorded displacement divided by $V$ has the required transverse component
and an algebraic longitudinal component, which is the interval shift.
The windows for height $h$ have bounds $\pm b_h$, where
$$
b_h=\sqrt{r^2-h^2}.
$$
If $r$ is transcendental over a real subfield $K$ containing the real
algebraic numbers and all the $h^2$, every used height has $h^2<r^2$.
The radical construction below supplies a rational-linear map that
vanishes on $K$ and sends each $b_h$ to $-1$. It sends the opposite bounds
to $1$, so the infinite component at $t=0$ persists for some $t>0$.

At positive $t$, all the active windows fit in the disk of physical radius
$$
r_t=\max_h\sqrt{h^2+\bigl(\max(0,b_h-t)\bigr)^2}<r.
$$
Evaluate a vertex with coordinate $x$ and label $(h,c)$ at the physical
point $c-V(x+ih)$. Every edge is realized by a legal disk rotation at $r_t$,
and the evaluation is injective on each label. The infinite component
therefore gives an infinite orbit at $r_t$, contradicting criticality.
The conclusion is `isAlgebraic_criticalRadius_over_of_parallel_slices`.
Taking $K$ to be the real algebraic numbers gives
`isAlgebraic_criticalRadius_of_parallel_slices` when the heights are
algebraic.
[Parallel-slice theorem and field version](../../TDCSG/CriticalRadius/ParallelSlices.lean)

### A rational-linear map for the radical endpoints

Write $s=r^2$ and list the distinct squared heights as
$\eta_1<\cdots<\eta_m<s$. For any real subfield $K$ and $s$ transcendental
over $K$, Lean constructs a $\mathbb Q$-linear map $D$ vanishing on $K$
and sending every $\sqrt{s-\eta_j}$ to $-1$ when $\eta_j\in K$.

Choose a real $u$ transcendental over $K$ between two successive squared
heights, or below $\eta_1$ for the first height. A rational translate of
$s$ in the desired interval suffices. Substitution $s\mapsto u$ embeds
$K(s)$ in $\mathbb C$ over $K$. Extend the embedding to the elements
of $\mathbb R$ algebraic over $K(s)$. The image of $\sqrt{s-\eta}$ squares
to $u-\eta$. Its imaginary part vanishes for $\eta<u$ and is nonzero for
$\eta>u$. Taking the imaginary part and extending by a rational vector
space basis gives a $\mathbb Q$-linear map on all of $\mathbb R$ that
vanishes on $K$.

Successively choose $u$ just below the next $\eta_j$ and above all
earlier ones. A real multiple of the corresponding linear map corrects
the value at $\sqrt{s-\eta_j}$ to $-1$ while keeping the values at the
earlier roots. This constructs the required $D$ for the finite list.
[Radical velocity theorem `exists_radical_velocity_over`](../../TDCSG/ForMathlib/RadicalVelocity.lean)

### Finitely many lines in several directions

The same algebraicity implication applies if the positions $a_i-p$ lie
on finitely many lines with algebraic anchors and directions. First
extract an injective walk in the graph of covered switch states $(a,c)$,
which has finite degree. Assign a containing line to each visited point,
with any choice at intersections. For any fixed displacement and pair
of nonparallel lines, the first line translated by that displacement
meets the second in at most one point. Thus there are only finitely
many possible steps between direction classes. An injective walk uses
only finitely many such steps, leaving a tail on one parallel family.
Normalizing its algebraic direction gives algebraic heights. An infinite
restricted physical orbit on finitely many algebraic lines also gives a
covered switch walk. Pulling the lines back through the finitely many
rotations and disk centres gives a finite algebraic line cover relative
to the phase. These constructions give an algebraicity criterion at
the critical radius and can produce a slice witness at any radius from
a suitable restricted orbit.
[Parallel-tail and restricted-orbit theorems](../../TDCSG/CriticalRadius/AlgebraicLines.lean)
