# One forward word for finite configurations

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Normalize the two centers to $0,1$. Take continuous real turn fractions
$f_c$ on $\mathbb R$, injective at positive radii. Apply each letter
$T_c z=c+e^{2\pi i f_c(|z-c|)}(z-c)$ to every coordinate. The
[chronological words](smoothing-separation.md) include the empty word.

* **Lean.** For any finite index type, the tuples with dense forward
  orbit form a dense countable intersection of open sets. For a
  prescribed tuple it suffices that its orbit closure contain a product
  of positive-radius circles with any centers. Both results allow
  arbitrarily large turns, either sign and integer turns.
* **Written.** Under the same assumptions any two nonempty open sets of
  tuples communicate at every sufficiently large exact word length.
  The starting tuple can depend on the length.
* **Written.** For real analytic profiles on positive radii with
  irrational access as defined below, every ordered tuple of distinct
  points has dense orbit. For analytic profiles, the
  [one-point hypotheses](smoothing-density.md) and a squared-radius
  logistic or cubic logistic profile at either center suffice.
  Repeated coordinates impose exactly their equality
  constraints, by applying the theorem after removing duplicates.

The last result lets one prescribe a binary membership pattern for a finite
set, using arbitrary open disks inside and outside a test region with
nonempty interior and exterior. It gives neither exact interpolation nor a
length bound for a fixed input. Generic density alone cannot give density
for every distinct input under the unrestricted Lean hypotheses. For
$f_0(r)=f_1(r)=r$ both centers are fixed by both letters.

## Propagating a product of circles in Lean

On any small arc of a positive circle centered away from $c$, the turn
$f_c(|z-c|)$ ranges over a nondegenerate interval $[a,b]$. Indeed the
arc has infinitely many points and each circle about $c$ meets it at
most twice. Choose two different positive radii and use continuity.
For a target phase $e^{2\pi i\theta}$ and **every** sufficiently large
$n$, the number $(\theta+\lceil na-\theta\rceil)/n$ lies in $[a,b]$.
Thus the $n$th power supplies exactly that phase somewhere in the arc.
This is [eventually_phase_on_arc](../../TDCSG/Smoothing/TupleArc.lean).

Let $K$ be closed and forward invariant and contain a product of circles.
Rotate each circle through an independent angle about $c$. For each
desired output choose a tiny arc about its preimage under this rotation.
The preceding argument gives inputs on the original circles with outputs
arbitrarily close to the desired tuple for a common large exponent.
A circle centered at $c$ stays unchanged and one can use the exact inverse
image there. Closedness puts the entire rotated product in $K$.

For fixed radii the set of admissible center tuples is closed, by
intersecting translates of $K$. It is invariant under independent rotations
about $0$ and $1$. Fix every coordinate except one. A nonempty slice
contains a positive circle about at least one center, and is invariant
under all rotations about both, hence under the injective profile $r\mapsto r$.
The [one-point propagation theorem](smoothing-density.md) fills that slice.
Change one coordinate at a time to fill the space of centers, and hence
$K$. See [eq_univ_of_product_sphere_subset and
denseRange_forwardWord_of_product_sphere](../../TDCSG/Smoothing/TuplePropagation.lean).

For a nonempty open target, the tuples missing it under every word form a
closed forward-invariant set. Any ball in this set would contain a whole
product of positive circles, forcing it to contain the target as well.
Thus the tuples hitting the target form a dense open set. Apply Baire to a
countable basis of nonempty open targets in the finite product of planes.
See [dense_hits_forwardWord and generic_denseRange_forwardWord](../../TDCSG/Smoothing/Tuples.lean).

## Prescribing large block lengths

This additional written argument permits intermediate targets. Fix a chain
of nonreal points $z_0,\ldots,z_m$ with successive pairs on a common
circle about alternating centers $c_0,\ldots,c_{m-1}$. Prescribe open
neighborhoods at every stage. Then for **every** choice of sufficiently
large block lengths $n_j$, some initial point visits the neighborhoods
in order under $T_{c_j}^{n_j}$. The thresholds are independent of one
another.

On either open half-plane the two radii $(r_0,r_1)$ are coordinates
with range $|r_0-r_1|<1<r_0+r_1$. Indeed the real part is
$(1+r_0^2-r_1^2)/2$ and the sign selects the imaginary part.
Continue the alternation to $c_m$. At stage $j$ take a small compact
rectangle in these coordinates about $z_j$ in the chosen half-plane.
Use the same nondegenerate interval $I_j$ for the radius about $c_j$
in stages $j$ and $j+1$, where this radius is preserved. At the final
stage use a fresh $I_m$ for the next radius. All rectangles fit by
shrinking the finitely many intervals.

Start with a path crossing $I_0$ in the first rectangle. Given a path
crossing $I_j$ at stage $j$, its angular coordinate about $c_j$ has
a continuous bounded branch in a half-circle. Under the block its lift
in revolutions gains $n_j f_{c_j}(r_{c_j})$. The endpoint difference
in magnitude exceeds three for all large $n_j$, uniformly in the path,
since the endpoints have distinct prescribed turns. Reverse the path
if necessary. Extract a subpath of the image going from one real ray
to the other through the desired half-plane, by taking the first
crossing of a suitable upper angle and the last preceding crossing of
the lower one. The radii about $c_j$ stay in $I_j$. On the two rays
the opposite radii are $|1-r_{c_j}|$ and $1+r_{c_j}$, bracketing all
of $I_{j+1}$ strictly by the rectangle condition. Another first and
last crossing produces a subpath inside the next rectangle crossing
$I_{j+1}$. The subpath retains all previous visits. Induct to finish.

For arbitrary nonempty open sets choose nonreal endpoints inside them.
The radius region is convex. Approximate the segment between the two
radius pairs by sufficiently fine horizontal and vertical steps, preserving
one radius at a time. A positive distance from the segment to the boundary
keeps the steps inside. Choose the half-plane at each stage freely. For
finitely many coordinates use the same subdivision and order, allowing
zero steps. Choose product neighborhoods inside the open sets and take the
maximum of the finitely many thresholds. This proves the claim for tuples.
Fix all but one block length at their thresholds and vary the remaining
length to obtain every sufficiently large total.

## From arbitrary distinct seeds to a product of circles

The rest is a written proof. Assume both profiles are real analytic on
positive radii. **Irrational access** means that from every single point
some forward word reaches a point with an irrational turn about a center
different from that point.

### Local motion in a closed orbit

Let $X$ be the closure of the simultaneous forward orbit. Each twist is
a homeomorphism with inverse given by negating its profile. Its inverse
preserves $X$ as well. For a fixed turn vector $\alpha$, compactness of
the torus gives a convergent subsequence of powers. Differences of
successive indices give positive powers tending to the identity, and
subtracting one gives forward powers tending to the inverse.

Write $D\alpha=b+A\beta$ with $D$ a positive integer, $b,A$ integral,
and $1,\beta_1,\ldots,\beta_s$ a rational basis for the span of one
and the turns. The closure contains every angular displacement
$A t\bmod 1$ for $t$ on the $s$-torus. Indeed $n\beta$ is dense.
For any target $a$, average $\prod_j\cos^{2m}(\pi(x_j-a_j))$ along
$n\beta$. The finite Fourier expansion has all nonconstant modes
averaging to zero by the geometric sum. Its constant coefficient is
$[4^{-m}\binom{2m}{m}]^s\ge(2m+1)^{-s}$ since the central coefficient
is maximal. Outside a fixed box about $a$ the product is at most
$\rho^m$ for some $\rho<1$. A missed box is therefore impossible.
Use powers divisible by $D$. A row of $A$ is nonzero exactly at an
irrational turn. Independence of rows is equivalent to rational
independence of the corresponding turns together with one.

Every nonempty relatively open subset of $X$ has, in each coordinate,
a projection whose closure has interior. Carry one tuple by a word to
irrational access in that coordinate. The image of the open subset is
relatively open. Small parameter displacements above give a projected
open arc with continuous lifts. Choose a compact nonreal subarc and a
compact neighborhood of its lifts inside the open image. Except at
countably many parameters the opposite turn is irrational, by injectivity
and two-circle intersection. At each such lift small opposite displacements
again give a projected arc inside that compact neighborhood's projection.
The sets of parameters for which **all** displacements of magnitude at
most $1/m$ lie in that projection are closed by compactness. Together
with the exceptional singletons they cover the subarc. Baire gives a
nontrivial subinterval of common width. The opposite radius varies
strictly on this nonreal subinterval, so opposite polar coordinates give
an open patch. Pull back by the inverse word in that coordinate.

Consequently every coordinate circle fiber, including radius zero, is
closed with empty relative interior. Exclude radii zero and one and all
rational-turn fibers at both centers. These form a countable family.
By Baire on the closed space $X$ we can avoid all of them in the open
set of distinct tuples, nonempty by the original seed.

### Breaking resonances

At a current center, vary $t$ in the parameter torus above. Every row is
nonzero. Each opposite squared radius is a nonconstant cosine expression
and stays positive because the current radius differs from one. Thus
opposite turns are analytic. Any given integer relation with one either
holds identically or cuts out a closed set of empty interior by analytic
continuation on a connected torus. Baire avoids all nonidentities at
once, including rational individual turns and opposite radius one
(use the same argument on the radius). Distinctness persists since equal
radii give equal displacements and unequal radii cannot collide.

Two independent rows give freely varying angles, so no opposite pair
relation is identical. For proportional rows write the centered vectors
as $x=r e^{i(ut+a)}$, $y=s e^{i(vt+b)}$ with nonzero integer speeds
$u,v$, using radians and the axis toward the other center. A pair
identity makes the opposite turns affine functions of one another with
nonzero slope. The first turn is an injective function of
$1+r^2-2r\cos(ut+a)$, and likewise for the second. Their least periods
and sets of extrema agree. Hence $|u|=|v|$ and
$b=(v/u)a\bmod\pi$. Thus $y=\lambda x$ or $y=\lambda\bar x$
with a fixed nonzero real $\lambda$, according to the speed signs.

For this pair to keep a relation at the following step it must pass the
same alignment test about the opposite center. Either
$(y-1)\overline{(x-1)}$ or $(y-1)(x-1)$ must be real.
One imaginary part has a nonzero second harmonic, the other is
$\pm(1-\lambda)r\sin(ut+a)$. Neither can vanish identically unless
$\lambda=1$. The same-speed case then collides, and opposite speeds
at equal radii are impossible because equal turns give identical rows.
Avoid the two proper zero sets already at the first step. After a
second generic choice all pairs are independent.

One further choice removes every higher relation. Suppose an integer
combination of opposite turns were constant. Choose a nonzero coefficient
at index $i$. For each $j\ne i$ choose a parameter shift annihilated by
row $j$ and sent to a half-turn by row $i$, possible by pair independence.
Apply successively the differences between translation by each shift
and the identity. Only summand $i$ survives. On it these are repeated
half-turn differences, equal after the first to multiplication by $-2$
at each further step. The first difference is nonzero as a function
by evaluating at the two opposite extrema. This contradicts constancy.
A single index needs only individual irrationality. The empty tuple
is immediate.

The resulting turns and one are rationally independent. The finite
Fourier argument now gives a whole product of circles in $X$. The
Lean propagation result completes the implication.

### Irrational access for squared-radius logistic turns

Assume the [one-point hypotheses](smoothing-density.md) at both centers,
including $0<|f_c(r)|<1/2$ for positive radii. At one center use
$\pm P(q)/n$ with $q=(1+\exp((s-R^2)/h))^{-1}$, squared radius $s$,
$h>0$, integer $n\ge2$ and $P(q)=q$ or $3q^2-2q^3$. Rationality of
the turn forces $q$ and then $\exp((s-R^2)/h)$ to be algebraic.

By one-point density reach an open shell about the other center avoiding
radii zero and one and all rational turns whose rotation trace has degree
at most two. Only finitely many are excluded. Such a trace is an
algebraic integer with all conjugates in $[-2,2]$ as a sum of a root
of unity and its inverse. This bounds its monic minimal polynomial's
integer coefficients, and each trace determines at most two phases.

An irrational turn finishes. Otherwise the rotation root $\xi$ has
trace $\lambda=\xi+\xi^{-1}$ of degree greater than two. Around its
polygon the opposite squared radii $s_j$ are a constant plus a first
harmonic. They cannot all coincide, since the circles meet at most twice.
For $d_j=s_{j+1}-s_j$ we have
$\lambda d_j=d_{j+1}+d_{j-1}$. Choose $t=|d_j|/h>0$. If every
opposite turn were rational, ratios of the algebraic exponentials above
and the recurrence would make $\exp(t\lambda^a)$ algebraic for
$a=0,\ldots,4$.

Here is the determinant contradiction. Take $D=m^3$ distinct numbers
$u_i=i_0+i_1\lambda+i_2\lambda^2$ for $0\le i_k<m$ integral. Put
$A_{ij}=\exp(tu_i u_j)$. This matrix is positive definite. Its quadratic
form is $\sum_{k\ge0}t^k(\sum_i v_i u_i^k)^2/k!$ and the first $D$
terms detect every nonzero vector by the Vandermonde determinant.

Each entry is a monomial of degree at most $9m^2$ in the five fixed
algebraic numbers. In the fixed number field they generate, clear their
denominators by a common integer $B>0$. Entries scaled by $B^{9m^2}$
are algebraic integers, with every conjugate bounded by $\exp(Cm^2)$.
The scaled determinant has nonzero integer field norm. Bound each other
conjugate by $D!\exp(CDm^2)$ and undo scaling. This gives
$\log|\det A|\ge-O(Dm^2+D\log D)$.

Keep the first $L=\lfloor D/2\rfloor$ terms of the exponential. The
polynomial matrix has rank at most $L$ as a sum of rank-one matrices.
The absolute remainder is bounded by
$\exp(Cm^2)(Cm^2)^L/L!\le\exp(-cD\log m)$ for large $m$, using
$L!\ge(L/e)^L$. By column multilinearity each surviving term has at
least $D-L$ error columns. The remaining entries cost at most
$\exp(Cm^2)$ apiece. The $2^D D!$ expansion factor leaves
$\log|\det A|\le-c'D^2\log m$, impossible. This establishes access
without a transcendence theorem.

## Replay and scope

Build `TDCSG.Smoothing.Tuples` and import it directly. In the namespace
`TDCSG.Smoothing`, check `#print axioms generic_denseRange_forwardWord`
and `#print axioms denseRange_forwardWord_of_product_sphere`.
For example, this checks communication between any two open balls of
ordered pairs, including balls about the fixed pair $(0,1)$.

```lean
import TDCSG.Smoothing.Tuples
open TDCSG.Smoothing Set Metric

example (x y : Fin 2 → ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ z ∈ ball x ε, ∃ l, ∀ i, dist (forwardWord id id l (z i)) (y i) < ε := by
  obtain ⟨z, ⟨l, hl⟩, hz⟩ := (dense_hits_forwardWord continuous_id continuous_id
    Function.injective_id.injOn Function.injective_id.injOn isOpen_ball
    (⟨_, mem_ball_self hε⟩ : (ball y ε).Nonempty)).exists_mem_open isOpen_ball
    (⟨_, mem_ball_self hε⟩ : (ball x ε).Nonempty)
  exact ⟨z, hz, l, (dist_pi_lt_iff hε).mp hl⟩
```

The [finite torus proof](smoothing-tuple-torus.md) covers the exact
single-letter closure, inverse invariance and the angular curves.
For a continuous left profile injective on positive radii with absolute
turns strictly between zero and a half there, and a signed squared-radius
logistic right profile of order at least two and nonzero width, the
[access theorem](smoothing-sigmoid-access.md) and
[unequal-speed argument](smoothing-sigmoid-sweep.md) prove simultaneous
density in Lean for every distinct tuple. The broader analytic-profile
argument, access via a cubic logistic profile, and mixing at every
sufficiently large exact length remain written results here.
