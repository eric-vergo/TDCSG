# Research directions for algebraic continuation

Eric Vergo and OpenAI GPT-6.3 Astra

Use the notation of [Algebraic continuation of two disk rotations](../algebraic-continuation.md).
The [holonomy theorems](../holonomy.md) characterize finite affine changes
of branch and describe inverse germs of a single cyclic quotient.
Whenever we invoke rigidity above $\alpha$, we assume equal orders
$n=5$ or $n\ge7$.
The main open problems are to identify the surfaces selected by disk
invariants and to decide attainment for finite-order turns. The statements
labelled deductions below are ordinary mathematical arguments. The proposed
computations and extensions are research questions.

## 1. Which Riemann surfaces does the puzzle select?

**Starting point.** [`Element.surface_spec`](../../TDCSG/Continuation/AnalyticSurface.lean)
gives a connected Hausdorff second-countable Riemann surface $X_e$ for
*every* holomorphic germ $e$. Projection $\pi_e$ is locally biholomorphic.
Even a square root on the punctured plane has this property. A branch
point over zero would require adding a point outside that space of
holomorphic germs. A surface becomes relevant to the disks only after
specifying a seed, an observable and the equations imposed on its germs.

**Deduction.** On a connected open union let $f$ be a holomorphic invariant.
Its section $x\mapsto[f]_x$ lies in one $X_e$, by connectedness, and
is an open embedding since the projection inverts it. Its image is stable
under strict transport by invariance. Conversely a section over the union
stable under every strict arrow evaluates to a holomorphic invariant, by
[`section_analytic`](../../TDCSG/Continuation/AnalyticSection.lean).
Above $\alpha$ only the sections of constant functions qualify. In this case $X_e$ is
itself the constant sheet over the plane, since that sheet is open,
its complement is open by the identity theorem, and it is connected.
An arbitrary germ at a transcendental point still passes every loop
test. That condition alone selects far too many surfaces.

**Next theorem.** For $1<r\le\alpha$, describe the image of the map
from holomorphic functions on the strict orbit quotient $Y_r$ to marked
surfaces $(X_e,e)$ of their pullbacks. Require the marking to remember
the actual function as well as the base projection. Distinguish a
single invariant section from a family of branches permuted by the moves.
A first formal milestone is the section correspondence in both directions.
A second is to determine when all branches over $\Omega_r$ in the same
component can be reached from the marked one by paths staying over
$\Omega_r$. Paths leaving that set may introduce additional branches.

### Two projections and the gluing problem

The [written quotient proof, §5](../proofs/analytic-radius.md) describes
$Y_r$ for $1<r\le\alpha$ by gluing two rotation quotients along the lens.
At a finite stabilizer of order $m$ the local quotient coordinate is
$(z-p)^m$. Away from the marked value, choose a local inverse branch
near each point of a chart overlap. For $m>1$ no single branch works
on a whole punctured disk about that value.
Thus the orbit projection can branch while $\pi_e$ remains
unramified. Keeping the stabilizer order at each marked point records
the local symmetry lost by passing to the ordinary quotient.

For order five start with the coordinates $w_L=(z+1)^5$ and $w_M=(z-1)^5$.
The overlap transition is $w_M=(w_L^{1/5}-2)^5$, choosing the root
with $z$ in the lens. A pair of holomorphic functions $F_L,F_M$ on
the coordinate disks must satisfy

$$
 F_L((z+1)^5)=F_M((z-1)^5)
$$

on the entire lens. Each separate fifth power provides an elementary
test of local descent. Neither alone solves the two-disk equation.
Seek a normalized univalent coordinate on $Y_r$ by matching Taylor
series on compact sublenses, fixing value and derivative at the image
of zero. Prove convergence and control the omitted boundary arcs before
using truncated coefficients as an invariant. For $r\le1$ the two
open disks are disjoint and the fifth powers give exact separate tests.

An elementary local check is to follow the inverse coordinate $w^{1/5}$
once around a marked point. The multiplier is $\exp(2\pi i/5)$ and the
integral of $dw/(5w)$ is $2\pi i/5$. Next compute the continuation of
both inverses along loops in the twice-punctured quotient using the lens
transition. Track domains of lifts as well as products of rotations.
A product alone does not guarantee a lift around the proposed loop.
Test whether these periods and the relative position of the two marked
points determine the normalized radius.

### Degeneration and natural observables

1. Track the gluing as $r$ passes one and approaches $\alpha$ from below.
   At $\alpha$ the open quotient still exists. Immediately above it the
   hull acquires shrinking periods. Quantify how far the normalized
   coordinate can continue across the rim while preserving both generator
   equations. Rigidity rules out extending a nonconstant invariant
   to the full union of two larger disks of radius above $\alpha$
   while preserving both equations. This leaves open where
   a particular branch first fails.
2. At $S$ the strict orbit quotient already fails the separation axiom
   that singletons be closed. A dense strict orbit misses the necklace.
   Its inverse image under the quotient map therefore fails to be closed.
   Study local sections on the complement of the necklace, then ask which
   have limits at the eight missing points. The analytic germ surface and
   this orbit quotient have different separation properties.
3. Use the fifth power $(z-Q)^5$ at the common corner as a local test
   above $\alpha$. It passes the primitive loop test, yet has no global
   invariant extension. Compare its analytic continuation as an entire
   polynomial with the branches obtained by affine pullback along words.
   Look for finite sets of germs permuted by the two generators and
   calculate the symmetric functions of those germs. If they glue
   holomorphically and invariantly on the whole open union, rigidity
   makes the resulting monic polynomial constant in the base point.
   Each continuous local root is then locally constant.
4. In varying families keep the disks labelled. First use the
   [square root of a moving center](../proofs/continuation-parameters.md)
   as a known two-sheet test. For distinct moving centers $c_1,c_2$,
   compare the square root of $c_2-c_1$ along a loop with the normalized
   quotient coordinate. Test winding around coincidence separately from
   paths tangent to a prefix contact. Return of a fixed affine word is
   proved. Monodromy of the gluing data needs a choice of normalization
   and a construction of the varying surfaces.

## 2. Can a pair of finite-order rotations miss its radius?

A missed infimum requires infinite closed orbits at **both** ends.
For the source this is the [finite gap](../../TDCSG/Continuation/Attainment.lean).
For the target reverse every approximating word and use the same gap.
In order five the interval left to study is $[R,S)$. The
[tangency examples](../proofs/continuation-tangency.md) use an infinite
group of linear parts even when each generator has finite order.
With two finite-order rotations the slopes form a finite group.
The source of accumulation would have to be translations.

A practical search should keep a fixed label, its two endpoint orbits
and successively cheaper words. Each improvement gives a new strict
reverse search from the target at the improved price. Exhaustion without
the source proves optimality even among other slopes. This disposed of
[all twenty twice-improving order-ten cases](../proofs/continuation-experiments.md)
by exact computation. A useful next certificate would contain a finite
list closed under all strict edges and a forward witness, checked in Lean
independently of the search. For a genuine counterexample one needs both
a family approaching one fixed label and an obstruction to every closed
word at the limit.

### The critical chord

The [fivefold chord calculation, §3](../proofs/critical-radius-n5.md)
uses $\zeta=\exp(2\pi i/5)$, $E=\zeta-\zeta^2$ and $F=E/\varphi$.
On $[-E,E]$ the two possible displacements $2F$ and $2F-2E$
implement irrational rotation modulo $2E$. The orbit of zero is dense
on that segment. Complex conjugation reverses the generators and gives
the nonparallel segment $[-\bar E,\bar E]$ through the same seed.
Both constructions use weak disk tests.

At $R$ the available transverse margins along longer itineraries can
shrink to zero. For the chord words from zero the inputs approach the
endpoint $E$ where the first left test of the last piece is tight.
Thus there is no common positive margin for that itinerary. Density on
two segments supplies no proof of planar accessibility. A stronger check
is already available from the finite-orbit islands below $S$, which
exclude density in the full union.

Track the minimum prefix slack along near returns and compare it to the
return displacement. Can one concatenate alternate directions inside
their actual domains, or prove a quantitative obstruction? Another test
is to take two pairs of long blocks whose variable displacements cancel
exactly, as in the tangency example. The endpoint and slope must remain
fixed while the maximum cost decreases. Any candidate at $R$ also needs
a proof that the closed critical component excludes the target label.

## 3. Other orders, inverse problems and regularity

1. **Mixed orders.** For orders $m,n$, the possible slopes lie in the
   roots of unity of order $\operatorname{lcm}(m,n)$. The orbit
   [supercritical results](../supercritical-radii.md) suggest trying
   recentering with this finite set. Establish common translations
   in every needed direction. Powers fixing a single center now give
   only a subgroup. The small-radius lens bounds must be checked at
   each center, and the period triangle needs an actual overlap.
   Start with $(3,4)$ and its reversal, using the existing searches.
2. **Outer contacts.** Determine what replaces the fivefold exceptional
   set at the universal threshold of other orders. At order twelve
   the computed outer necklace exit leads to a finite orbit of 64 points.
   The contact radius and universal infinitude cannot be identified by
   the exit calculation alone. Separate the endpoint orbit problem
   from the stabilizer calculation needed for exact motion labels.
3. **Inverse data.** Above $\alpha$ all global analytic invariants are
   constant, even where legal domains have holes. If the ambient geometry
   and generating restrictions are forgotten, which data recover them?
   At five and $S$ the hull and strict action on the very same base
   differ. A test of the full hull formula cannot identify the missing
   arrows. Compare what can be recovered from labelled radii, from the
   endpoint ultrametric alone and from stabilizers along its balls.
   If the normalized centers, angles and base are given, the original
   tests can of course be reconstructed directly.
4. **Quantitative extension.** Determine the largest ball allowing
   word changes for the left turn at zero, and the number of words
   required on smaller compact balls. Above $T$ the first question
   reduces to distance to the complement of $E_A$. The second involves
   the shapes of individual prefix intersections. A parallel question
   is whether smooth invariant solutions of a prescribed elliptic
   equation exist throughout the low-radius range. For the positive
   Laplace eigenvalue problem see [the cone-point regularity question](../proofs/analytic-radius.md).

## 4. Measuring finite orbit samples

The [tensor test](../continuation-tensors.md) assigns a shared binary index
to each observed orbit. At the fivefold upper endpoint the resulting
perimeter bound separates strict and closed transport. The [phase equations](../../TDCSG/Tensor/PhaseTaylor.lean)
detect a primitive loop as an inconsistency. When consistent, a change
of basis removes the prescribed gains. One open question is how to
retain the gains as variables and position them geometrically so that
the resulting cut ranks detect further rotation data. Another is to
prove the [unrestricted wire bound](../proofs/tensor-cuts.md) in Lean when
each summand may have a different wire product.
