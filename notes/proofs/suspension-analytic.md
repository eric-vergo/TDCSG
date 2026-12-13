# Chord periods and analytic continuation

Eric Vergo and OpenAI GPT-6.3 Astra

The [suspension torus](suspension-torus.md) records a choice of return
words. An [analytic element](../holonomy.md) consists of a base in the
complex plane and a holomorphic germ there. The two spaces fit together
via a covering and a separate displacement calculation.

## A common covering plane

Let $T=(\mathbb R/\mathbb Z)^2$ and $\pi(z)=([\Re z],[\Im z])$.
This is a surjective covering with fibers $z+\mathbb Z+i\mathbb Z$.
Indeed the two circle projections are local homeomorphisms, so their
product is an open quotient homomorphism with discrete kernel.
The line $z+t(\tau+i)$ projects to the suspension flow.

Given a torus path starting at $\pi(z)$ and an entire function $f$, there
is a unique path of elements starting at $[f]_z$ projecting to the given
path by base followed by $\pi$. Lift first to the plane and then take
the germ of $f$ everywhere. Uniqueness holds first for the base by
covering theory, then for the germs by analytic uniqueness. The same
proof works for maps from any simply connected, locally path connected
space with one chosen initial point. A torus loop can end upstairs at
$z+m+ik$. This gives a germ of the same function at a different base
when $(m,k)\ne(0,0)$. Holonomy around a plane loop instead compares
germs at the same base.

There is no continuous open map from $T$ to the space of analytic
elements. Projection to the plane would give a nonempty compact open
image, impossible by connectedness and noncompactness. Moreover, if a
continuous map has entire base after pulling back along $\pi$, that base
is bounded by compactness, hence constant by Liouville. Uniqueness of
lifts forces the entire map of elements to be constant.

See [AnalyticTorus](../../TDCSG/Suspension/AnalyticTorus.lean),
`torusProj_covering`, `torusProj_eq_iff`, `entire_lift`,
`no_open_elements` and `elements_constant`.

## What the deck lattice measures

Write $D=2HV$ for the directed full chord of the
[chosen itinerary](suspension-itinerary.md). Define
$$
d_\tau(m,k)=k\tau-m,\qquad \rho(m,k)=d_\tau(m,k)D.
$$
After $k\ge0$ returns from phase $0\le x<1$, the global word acts by
translation by $\rho(\lfloor x+k\tau\rfloor,k)$. Indeed the endpoint phase
is $\{x+k\tau\}$ and the difference of planar points is the phase
difference times $D$. This counts wraps even at equality. The integer
pair records the lattice correction for the lifted flow. The flow
segment itself generally has distinct endpoints on the torus.

For irrational $\tau$, the homomorphism $d_\tau$ is injective and has
dense image in $\mathbb R$ by the irrational two-generator subgroup
criterion. Thus $\rho$ is injective and dense along its line. This
uses the full lattice. The selected displacements from a fixed phase
remain bounded. The cover lifts to $(x,y)\mapsto(2y-5x,y)$, so
$$
d_\alpha(-5m+2k,k)=-5d_\beta(m,k)
$$
by $\alpha+5\beta=2$. This compares normalized periods. The planar vectors
$D$ differ, and the chosen half-open representatives can change by
additional whole chords.

The real-linear map $z\mapsto(\tau\Im z-\Re z)D$ has these increments
under lattice translations and is constant along the lifted flow.
No entire map has these increments. In fact for any entire $F$ with
constant increments on the lattice, $F'$ descends to the compact torus
and hence is bounded. Thus $F(z)=F(0)+az$. The horizontal period gives
$a=-D$ and the vertical one gives $ai=\tau D$, impossible for real
$\tau$ and $D\ne0$.

See [AnalyticPeriods](../../TDCSG/Suspension/AnalyticPeriods.lean),
`transverse_injective`, `transverse_dense`, `transverse_cover`,
`Chord.path_global_period` and the results `liftCover_lattice`,
`affine_of_increments`, `Chord.develop_add`, `Chord.develop_flow`
and `Chord.no_entire_development` in AnalyticTorus.

## Which whole germs agree?

Take a selected word path of cost strictly below the radius, with
planar endpoints $a,b$ and $s=b-a$. Choose any continuous plane path
$\gamma$ between them. Its choice is separate from the disk tests.
The disk motion sends $[u]_a$ to $[u(\cdot-s)]_b$.

1. If continuation along $\gamma$ reaches $[v]_b$, agreement holds
   precisely when every centered Taylor coefficient agrees. This follows
   from preservation by the motion and injectivity of the coefficient
   sequence. If one route works, a second works exactly when following
   the second then reversing the first lifts back to the initial germ.
   Splitting that loop and reversing its second lift proves sufficiency.
2. For entire $u$, agreement is equivalent to $s$ being a period of $u$,
   since continuation always reaches the same function and germ equality
   extends by the identity theorem. If both one-step displacements
   $\tau D$ and $(\tau-1)D$ are periods at irrational slope, so are all
   lattice displacements. Continuity gives equality along the full line
   through zero and the identity theorem gives constancy.
3. Suppose $q\circ u=f$ near $a$, with $q,f$ entire and $q$ injective
   on a neighborhood of $u(a)$. For a lift reaching $[v]_b$, agreement
   holds exactly when $v(b)=u(a)$ and $s$ is a period of $f$.
   Composition and uniqueness give $q\circ v=f$ near $b$. Agreement
   therefore gives the period by analytic uniqueness. Conversely the
   period makes $q\circ v=q\circ u(\cdot-s)$ there. Equality at the
   center keeps both arguments in the injective neighborhood after
   shrinking, so one can cancel $q$.

For example, a logarithm branch satisfies $q(w)=\exp w$, $f(z)=z$,
with $q$ locally injective everywhere. Even along a path avoiding zero,
no nonzero displacement works. In particular at irrational slope any
positive number of prescribed returns has nonzero displacement by
injectivity. The logarithm's own branch changes around zero affect
values at a fixed base, distinct from translating the covering plane.

The three tests are formalized in
[AnalyticTransport](../../TDCSG/Suspension/AnalyticTransport.lean)
as `Chord.lift_motion_iff_coeff`, `lift_motion_iff_loop`,
`lift_motion_iff_periodic`, `constant_of_return_periods` and
`lift_motion_iff_branch`. The logarithm example and the interpretation
of a torus loop are written consequences.
