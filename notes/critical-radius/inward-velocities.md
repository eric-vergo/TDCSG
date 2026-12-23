# Persistence under unequal inward velocities

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

The [Lean persistence theorem](../../TDCSG/CriticalRadius/IntervalInwardPersistence.lean)
`exists_pos_infinite_component_of_weakInward` allows different speeds at
every endpoint, including zero. It assumes algebraic shifts and a
[rational-linear velocity map](../../TDCSG/CriticalRadius/IntervalInward.lean)
that vanishes on all real algebraic numbers. The proof below also works
for arbitrary real shifts when the map vanishes on those shifts.
The [equal-speed theorem](../../TDCSG/CriticalRadius/IntervalPersistence.lean)
is the case with lower velocities $1$ and upper velocities $-1$.

Strict signs give a [positive width relation](#positive-width-relation)
for critical slices, including the nonzero algebraic value used in the
[odd-degree argument](affine-height.md#odd-degree-over-the-radius).

## Persistence theorem

Take finitely many labels $i$ with bounded closed windows $[\ell_i,u_i]$
and finitely many oriented edge types $e:i\to j$ with real shifts $s_e$.
An occurrence $(e,x)$ joins $(i,x)$ to $(j,x+s_e)$ whenever both
coordinates belong to their windows. Traverse edges in either direction.
Keep separate types even when they give identical edges. An interval
with reversed bounds is empty.

Write $G^t$ for the uniform erosion with windows $[\ell_i+t,u_i-t]$.
Suppose a single $\mathbb Q$-linear map $D:\mathbb R\to\mathbb R$ satisfies
$$
 D(s_e)=0,\qquad D(\ell_i)\ge0,\qquad D(u_i)\le0 .
$$
Put $F_\tau(z)=z+\tau D(z)$ and let $H_\tau$ use windows
$[F_\tau(\ell_i),F_\tau(u_i)]$ with the same shifts.

**Weakly inward velocities.** If $G^0=H_0$ has an infinite component,
then $H_\tau$ has an infinite component for some $\tau>0$, hence for all
sufficiently small $\tau>0$ by nesting. The conclusion concerns the
specified deformation, which may fix some windows.

**Strictly inward velocities.** If $D(\ell_i)>0$ and $D(u_i)<0$ for all
$i$, an infinite component at zero implies an infinite component in
some $G^t$ with $t>0$. This is `exists_pos_infinite_component_of_inward`.
Indeed the minimum $m$ of the finitely many inward speeds
$D(\ell_i),-D(u_i)$ is positive, so $H_\tau\subseteq G^{m\tau}$.
The existence of a component ensures there is at least one label.

To prove the weak statement by contradiction, assume that every
$H_\tau$ with $\tau>0$ has only finite components. For each fixed
$t>0$ the **reverse inclusion** $G^t\subseteq H_\tau$ holds for all
sufficiently small positive $\tau$. Each endpoint moves a distance
less than $t$ by continuity, and there are finitely many endpoints.
Thus all components of $G^t$ are finite as well. This direction of
inclusion works even when a speed vanishes.

We use two facts about $F_\tau$. It fixes all signed sums of shifts, so
$F_\tau(z-d)=F_\tau(z)-d$ for each such offset $d$. On any fixed finite
list of reals it preserves the order, including ties, for sufficiently
small $\tau$, by continuity in $\tau$ of each entry. Every application
below uses a finite list. The map $D$ need only be defined on the
rational span of the shifts and endpoints.

## The cutoff with fixed priority

For $e:i\to j$ put
$$
 L_e=\max(\ell_i,\ell_j-s_e),\qquad U_e=\min(u_i,u_j-s_e).
$$
Availability in $G^t$ means $L_e+t\le x\le U_e-t$. For all sufficiently
small $\tau>0$, availability in $H_\tau$ means
$F_\tau(L_e)\le x\le F_\tau(U_e)$, by the finite comparisons above.

In **every** graph use decreasing original clearance $U_e-x$ as the
priority, breaking ties by a fixed linear order of types. Equal type
and clearance determine $x$, so this is a strict total order. Translating
all occurrences by one amount preserves it. Discard an available
occurrence exactly when its two endpoints are joined by a path of
strictly earlier available occurrences. This allows the empty path for a
loop at a single vertex. The kept edges form a spanning tree on each
finite component. Such a component has finitely many occurrences by
finite degree. Processing them in order preserves connectivity of
each processed prefix and adds no cycle.
[Forest count](../../TDCSG/CriticalRadius/IntervalForest.lean)

The [moving cutoff](../../TDCSG/CriticalRadius/IntervalInwardCutoff.lean)
and the [uniform cutoff](../../TDCSG/CriticalRadius/IntervalCutoff.lean)
use the same reference component. For each
type $e$, either there are no discards in any $G^t$ with $t>0$ or
there is a number $c_e$, a lower endpoint minus a signed sum of shifts,
such that **among available occurrences**
$$
\begin{aligned}
 (e,x)\text{ is discarded in }G^t
     &\iff x-t\ge c_e &&(t>0),\\
 (e,x)\text{ is discarded in }H_\tau
     &\iff x\ge F_\tau(c_e) &&(0<\tau\text{ sufficiently small}).
\end{aligned} \tag{1}
$$
If no positive uniform erosion has a discard of type $e$, there is one
further possibility in the weak case. A discard in $H_\tau$ lies in
$G^0$ together with its earlier path, by nesting. If $x<U_e$, set
$\varepsilon=(U_e-x)/2>0$. Translate the occurrence and path to the
right by $\varepsilon$. All lower tests now have at least
$\varepsilon$ clearance. Each earlier occurrence started with upper
clearance at least $U_e-x=2\varepsilon$, so all upper tests still have
at least $\varepsilon$ clearance. Priority is unchanged. This gives a
discard in $G^\varepsilon$, a contradiction.

Thus only $x=U_e$ can be discarded in this case. If it is discarded
at some $\tau>0$, the same earlier path persists at every smaller
positive parameter. For all sufficiently small such parameters the
availability interval contains $U_e$ and lies in $[L_e,U_e]$, so
$F_\tau(U_e)=U_e$. The discard set is then the stationary singleton
$[F_\tau(U_e),F_\tau(U_e)]$. If there is no such discard the set is
empty. The Lean theorem `WeakInward.kept_deform_cutoff` covers these
cases as well as (1).

Fix $e$. Describe a path joining the ends of $(e,x)$ relative to $x$.
Write $(k,x+d)$ for a path vertex and $(f,x+d_f)$ for an occurrence
in its listed orientation, even on a backwards step. All offsets are
signed sums of shifts. The occurrence is earlier precisely when
$$
 U_f-d_f>U_e\quad\text{or}\quad U_f-d_f=U_e\ \text{and } f<e .
$$
Consequently at any available $(e,x)$ in $G^t$ all upper tests on an
earlier path hold automatically, since $x\le U_e-t\le U_f-d_f-t$.
The lower tests reduce to
$$
       \lambda(P)=\max_{(k,d)\text{ on }P}(\ell_k-d)\le x-t ,
$$
including both ends, also for the empty path.

Suppose $(e,x_0)$ is discarded in $G^{t_*}$ for some $t_*>0$. Take
$t_0=t_*/2$ and let $C$ be the component of its source in $G^{t_0}$.
Among the earlier paths there joining its ends, choose $P_*$ minimizing
$\lambda$ and put $c_e=\lambda(P_*)$. The minimum exists since $C$ is
finite and every maximum is one of its vertex levels
$\ell_k-(z-x_0)$ for $(k,z)\in C$. The original witness gives
$$
                     L_e\le c_e\le x_0-t_*<x_0-t_0 . \tag{2}
$$
In $G^t$ the path $P_*$ translates to every available occurrence with
$x-t\ge c_e$. Any earlier witness for $x-t<c_e$ translates back by
$x_0-x$ into $C$, by the upper tests and (2), and would have a smaller
maximum. This proves the first line of (1).

Choose $\tau>0$ sufficiently small for the following comparisons,
simultaneously for all types with a witness.

1. $F_\tau(c_e)<x_0-t_0$ by (2).
2. The order of the finite list of vertex levels of $C$ is preserved
   by $F_\tau$.
3. For each occurrence of $P_*$, the inequality
   $U_f-d_f\ge U_e$ gives
   $F_\tau(U_f)-d_f\ge F_\tau(U_e)$. A tie remains a tie since
   $D(d_f)=0$.

At any available $(e,x)$ in $H_\tau$ with $x\ge F_\tau(c_e)$,
translate $P_*$ by $x-x_0$. Its lower tests hold by item 2, because
each moved lower test is $F_\tau(\ell_k-d)\le x$. Its upper tests
hold by item 3 and availability. Its priority comparisons are unchanged.
This proves discard, including at equality.

Conversely, suppose $x<F_\tau(c_e)$ and an earlier witness exists in
$H_\tau$. Each of its vertices satisfies
$$
              \ell_k-d \le F_\tau(\ell_k-d)\le x < x_0-t_0 .
$$
Thus translating the witness by $x_0-x$ meets every lower test in
$G^{t_0}$. All upper tests there follow from the original priority and
availability of $(e,x_0)$. Hence the whole translated path lies in $C$.
Its maximum level is at least $c_e$, so by item 2 a vertex of the
original witness requires $x\ge F_\tau(c_e)$, a contradiction. This
proves (1). The translation into $C$ is what allows the same $\tau$
bound for every competing path, regardless of its length.

In Lean, `exists_cutoff` supplies the minimizing walk and the strict
margin in (2). `Cutoff.discard_iff` and
`Cutoff.eventually_discard_deform_iff_of_weakInward` give the two
tests in (1).
The proof compares the vertex levels with $c_e$ and the upper tests
with $U_e$ on the component reached using only earlier occurrences.
This subset of $C$ contains every translated competing walk.

## The integral and the limit

Integrate over the real coordinate with Lebesgue measure and sum over
labels. Let $W(\tau)$ integrate the reciprocal of component size in
$H_\tau$, using zero on infinite components and outside the windows.
Let $T_N(\tau)$ impose the additional restriction to sizes at most $N$.

We use the [fixed-window bound](../../TDCSG/CriticalRadius/IntervalAnchors.lean)
on sizes of finite components, even in the presence of infinite ones.
It applies separately to each fixed system with arbitrary shifts.
Indeed, only finitely many components contain endpoints. Translate any
other finite component to the right until a vertex reaches an upper
endpoint or an excluded neighbor reaches a lower endpoint from below.
There are finitely many such tests. At that first event the translate
is a whole component for the windows open on the left and closed on
the right. No excluded neighbor has entered. It contains an upper
endpoint or a potential neighbor of a lower endpoint. These finitely
many vertices in a single half-open system bound the remaining finite
sizes by the sizes of their finite components. Empty labels can be
omitted here.

For small positive $\tau$, give each vertex the tally $1$ minus the
number of kept occurrences sourced there, and use zero off the windows.
The tally sums to one per component. Its integral equals $W(\tau)$.
To see this, each vertex sends its tally divided by its component size
to each vertex of that component, including itself. It receives in total
the reciprocal of the size. The fixed-window bound for this $\tau$
bounds the path lengths needed to test connectivity, hence only
finitely many target labels and offsets occur per source label. For
each pair, translation of the coordinate equates the sent and received
integrals. The connectivity and size tests use finitely many translated
intervals. The tally uses (1) and the possible singleton test. These
are bounded measurable functions of bounded support.
[Mass transport](../../TDCSG/CriticalRadius/IntervalTransport.lean)

Thus $W(\tau)$ is total window length minus total kept length. For a
type with a cutoff, its kept set is exactly
$$
 [F_\tau(L_e),F_\tau(U_e)]\setminus [F_\tau(c_e),F_\tau(U_e)] .
$$
Otherwise the kept set is the entire availability interval, possibly
with its upper endpoint removed. This does not change its length.
Therefore there is a constant $a$ with $W(\tau)=F_\tau(a)$ near zero on the positive side.
Indeed, order the finitely many intercepts. Each length is a sum of
differences of consecutive moved endpoints, ignoring singleton cells.
The same rational-linear rule holds for the signed sum. This uses the
cutoff formula only at positive parameters and makes no assertion
about a spanning forest at zero.
[Moving intervals](../../TDCSG/ForMathlib/MovingIntervals.lean) ·
[Vertex weights](../../TDCSG/CriticalRadius/IntervalWeights.lean)

For each fixed $N\ge1$, the truncated weight is determined by the ball
of graph radius $N$ at the root. If it contains at most $N$ vertices it
is the whole component, since a shortest path going farther would already
supply $N+1$ vertices inside. Otherwise the weight is zero. For each root
label only finitely many paths of length at most $N$ need be tested.
Their vertex tests on the root coordinate have endpoints
$F_\tau(\ell_k-d),F_\tau(u_k-d)$, and coincidences of vertices depend
only on labels and offsets. The ordering of these endpoints is stable
near zero. The weights on the intervening intervals are rational, so
$$
                      T_N(\tau)=F_\tau(T_N(0))
$$
for sufficiently small $\tau>0$, with the neighborhood allowed to depend
on $N$.
[Finite shape tests](../../TDCSG/CriticalRadius/IntervalShape.lean)

All moved windows lie inside the original ones. Hence
$$
 0\le W(\tau)-T_N(\tau)
       \le \frac{\sum_i\max(u_i-\ell_i,0)}{N+1}.
$$
First let $\tau$ decrease to zero with $N$ fixed. The same bounds hold
for $a-T_N(0)$. At zero the fixed-window bound gives $N_0\ge1$ with
$T_N(0)=T_{N_0}(0)$ for all $N\ge N_0$. Letting $N$ increase now gives
$a=T_{N_0}(0)$. Both affine expressions therefore agree for all
sufficiently small positive $\tau$.
[Stabilization](../../TDCSG/CriticalRadius/IntervalLimit.lean)

We now choose the root **after** fixing $N_0$. In the infinite
component at zero, at least one label $i$ occurs at infinitely many
distinct coordinates. The finite activity tests for this label and
bound $N_0$ have only finitely many endpoints $\ell_k-d,u_k-d$.
Choose a vertex $(i,x)$ in the component avoiding all of them. In
particular $(i,x)$ is active, since inactive vertices are isolated.

For all sufficiently small $\tau>0$, every $z\in(x,x+\tau)$ has the
same activity tests in $H_\tau$ as $x$ had at zero. Indeed each test
endpoint below $x$ stays below $x$ and each one above $x$ stays above
$x+\tau$, by strict comparison at zero and continuity. This works even
when a lower and an upper test coincide elsewhere. If the component
of $(i,z)$ had at most $N_0$ vertices, the shape test would give the
same bound at $(i,x)$, a contradiction. That component is finite by
assumption, so the omitted reciprocal weight is positive throughout
the open interval and nonnegative everywhere. This contradicts
$W(\tau)=T_{N_0}(\tau)$ and proves
[persistence](../../TDCSG/CriticalRadius/IntervalInwardPersistence.lean).

## Positive width relation

**Corollary.** Suppose the windows are symmetric, $[-b_i,b_i]$, and
the shifts belong to a $\mathbb Q$-vector subspace $A\subseteq\mathbb R$.
Assume an infinite component at zero and only finite components at
every positive uniform erosion. Then there are nonnegative integers
$n_i$ on the positive half-widths with
$$
                 0<\sum_{i:\,b_i>0} n_i b_i\ \in A . \tag{3}
$$
One may take $A$ to be the rational span of the shifts. In particular,
for algebraic shifts the value is algebraic. Dividing by $\sum_i n_i$
gives a rational convex combination with positive algebraic value in
this case. Empty and singleton labels can be dropped first. Deleting
finitely many vertices from an infinite connected graph of finite
degree leaves an infinite component, since only finitely many pieces
can be adjacent to the deleted vertices.

For algebraic shifts and strictly positive half-widths, the
[Lean proof](../../TDCSG/CriticalRadius/IntervalPositiveWidths.lean)
gives the rational convex combination in
`exists_pos_isAlgebraic_convex_combination_halfWidths` and the integer
sum in `exists_pos_isAlgebraic_sum_halfWidths`. It separates the
half-widths from the real algebraic numbers by a rational-linear
functional when no positive combination exists. The argument below
allows an arbitrary rational subspace $A$ containing the shifts.

For the **nonzero value alone**, put
$B=\operatorname{span}_{\mathbb Q}\{b_i:b_i>0\}$.
If $A\cap B=\{0\}$, the map $D(a+b)=-b$ on $A+B$
is well defined and moves every positive window strictly inward,
contradicting persistence. Thus some rational linear combination of
the positive half-widths is a nonzero member of $A$. With the unit
speed condition $D(b_i)=-1$ one instead obtains a signed affine
relation, whose value could be zero. For example $2b_1-b_2=0$ when
$b_2=2b_1$ already precludes a common speed.

For **nonnegative coefficients**, choose a rational basis of $(A+B)/A$
and let $v_i\in\mathbb Q^r$ be the coordinate vector of the class of
$b_i$. If zero lies outside the real convex hull of the $v_i$, take a
point $w$ of that compact hull nearest to zero. Minimizing squared norm
along each segment from $w$ to $v_i$ gives
$w\cdot v_i\ge\|w\|^2>0$. The negative dot product with $w$ composed
with the quotient coordinates is then rational-linear, zero on $A$
and negative on every $b_i$, again impossible. Hence zero is in the
hull. Keep the support of a convex representation of zero and solve
the equations $\sum_i q_i v_i=0$, $\sum_i q_i=1$ there. Their rational
coefficients allow rational solutions arbitrarily close to the given
one by row reduction and rational approximation of the free variables.
Keep each supported coefficient positive and clear denominators.
This proves (3).

### Restriction to heights approaching the boundary

Fix an injective infinite ray, which exists by finite degree and
infinitude of a component. Retain labels on which $b_i-|x|$ becomes
arbitrarily small arbitrarily far along the ray. There is at least one,
since otherwise a tail survives a positive uniform erosion. Choose one
retained half-width $b_*$. On a common tail all other labels have
slack bounded below by a positive constant. For each such label choose
a new half-width, a positive rational multiple of $b_*$ strictly below
its old half-width and still at least the absolute value of every tail
coordinate on that label. Such choices exist by density. The narrowed
system still has an infinite component and inherits finiteness after
each positive erosion. Applying (3) and substituting these multiples
gives (3) using only retained labels.

For disk slices $b_i=\sqrt{R^2-y_i^2}>0$, a positive uniform erosion
fits in a smaller disk at the same heights. Each surviving slice has
$x^2+y_i^2\le (b_i-t)^2+y_i^2<R^2$, and there are finitely many labels.
Thus finiteness below the critical radius gives the erosion hypothesis.

In [SliceRelation](../../TDCSG/CriticalRadius/SliceRelation.lean),
`exists_pos_isAlgebraic_convex_boundary_slice_width_of_parallel_slices`
gives a rational convex combination with positive algebraic value for
an infinite critical switch walk on finitely many parallel slices.
It uses only heights of positive half-width approached arbitrarily close
to the boundary on every tail. The proof takes a ray with a tail strictly
inside the disk, so singleton slices drop out. If the retained half-widths
admitted an inward velocity, each slice with slack could be narrowed
using $b_*+q$ for some $q\in\mathbb Q$. This keeps the velocity of
$b_*$ and would produce an infinite orbit at a smaller radius.
The argument gives no uniform bound on the integers in (3).
