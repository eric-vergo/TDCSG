# What algebraic structure survives analytic continuation?

Eric Vergo and OpenAI GPT-6.3 Astra

**Every analytic continuation belongs to a simultaneous isomorphism of
complex algebras of germs.** A stronger interpretation requiring a disk
word to transport any given function by a change of coordinates fails,
even for the identity function. For inverse branches of the cyclic quotient,
disk words do give the exact loop action on the *values* of the branches.

## The universal statement

Fix a path $\gamma$ from $x$ to $y$ in the plane. A germ is a function up
to agreement on some neighborhood of its marked point. A lift is a
continuous path in the [space of holomorphic elements](../../TDCSG/Continuation/AnalyticSpace.lean)
projecting to $\gamma$. Let $A_\gamma$ consist of all germs at $x$ admitting
such a lift. For the reversed path $\bar\gamma$, define $A_{\bar\gamma}$
at $y$ in the same way.

[BridgeLift](../../TDCSG/Continuation/BridgeLift.lean) and
[BridgeAlgebra](../../TDCSG/Continuation/BridgeAlgebra.lean) prove

$$
 T_\gamma:A_\gamma\;\xrightarrow{\sim}\;A_{\bar\gamma}
 \quad\text{as }\mathbb C\text{-algebras},\qquad
 T_\gamma a=b\iff\text{a lift goes from }a\text{ to }b.
$$

The Lean names are `AnalyticPath.continuation` and `continuation_iff`.
The ambient germs use Mathlib's neighborhood filter. Membership in the
subalgebra requires a lift by actual holomorphic elements, so in particular
it requires an analytic representative. Here is the argument.

1. Uniqueness of lifts makes the endpoint a function. Reversing the lift
   gives the inverse function.
2. Near any parameter, two simultaneous lifts are represented by two
   fixed analytic functions. Their sum and product represent the pointwise
   sum and product of the lifted germs throughout that neighborhood.
   This proves continuity of both new lifts. Entire functions lift along
   every path, including every constant and the coordinate $z\mapsto z$.
3. Consequently for $P\in A_\gamma[X]$ and $a\in A_\gamma$,
   $P(a)=0$ if and only if $(T_\gamma P)(T_\gamma a)=0$, where
   $T_\gamma P$ applies the map to **every coefficient**
   (`polynomial_relation`). The coefficients may themselves be multivalued.
4. For a subsequent path $\delta$, the domain of the concatenation consists
   exactly of those $a\in A_\gamma$ for which $T_\gamma a\in A_\delta$.
   Cut a lift at the midpoint, or glue two lifts with equal middle germs.
   On that domain the map is $T_\delta T_\gamma$
   (`mem_domain_trans`, `continuation_trans`).

This is a structural result. The endpoint is chosen from a proof of lift
existence. It supplies neither a decision procedure for membership nor a
finite algebraic calculation of a new germ from the starting one. Even a
loop need not act on every analytic germ at its starting point.

## Why coordinate changes alone cannot suffice

[BridgeTransport](../../TDCSG/Continuation/BridgeTransport.lean) separates
two operations. A strict affine motion $g$ sends $[f]_x$ to
$[f\circ g^{-1}]_{g(x)}$. Its global formula acts continuously on the
space of elements. Thus a lift over $\gamma$ gives one over $g\gamma$,
and any lift there with the prescribed initial germ agrees throughout
(`Element.push_unique`). This uses the formula globally without claiming
the word remains legal along the path.

Every such pullback preserves the marked value. Take any two distinct
points joined by a strict motion, and analytically continue the identity
along their line segment. Its value changes from $x$ to $y$, ruling out
*every* pullback between the points (`identity_counterexample`).

## When the function being continued is the motion

Let $\Omega$ be the open union of the disks. Suppose a path of elements
starts at the germ of a strict motion $g$, and the base and marked value
remain in $\Omega$. The function $g$ is entire, so lift uniqueness forces
the moving germ to be $[g]_{\gamma(t)}$. Its base stays in the overlap
$\Omega\cap g^{-1}\Omega$. The connected component containing the path
is open, which admits the extension rule for the analytic hull.
[Bridge](../../TDCSG/Continuation/Bridge.lean) proves this even for an
initial hull label (`Hull.continue_path`).

Requiring a strict realization at every parameter, allowing different
words, is equivalent to fullness (`pathFull_iff_full`). Indeed a path has
connected image. Conversely an open overlap has path-connected components,
so a path tests any other point of the component containing a strict seed.
Equality of entire motion germs forces equality of their global labels.

For $n=5$ or $n\ge7$, the exact range is
$r\le\sec(\pi/n)$ or $r>\mathrm{superRadius}(n,n)$.
At rotation order $5$ this reads
$r\le\sqrt5-1$ or $r>2\sqrt{4-\sqrt5}$
(`pathFull_iff`, `pathFull_five_iff`). At the upper endpoint,
`five_exit_path` produces an analytic path of the left turn ending at
`fiveContact`. The contact is in the closure of the strict domain and
inside the overlap. Choose a strict seed in its open component and join
it to the contact there. At the contact the least radius is exactly the
given radius, precluding any strict word.

## The cyclic inverse problem

[BridgeInverse](../../TDCSG/Continuation/BridgeInverse.lean) treats any
entire $q$. The inverse equation $q\circ u=\mathrm{id}$ as germs persists
along an analytic path by applying $q$ to the lift and using uniqueness.
The chain rule makes $u(w)$ a regular point of $q$, meaning
$q'(u(w))\ne0$. Conversely local inversion at a regular point determines
an inverse germ. The local inverses agree with the same representative in
a neighborhood, proving continuity. Thus evaluation is a homeomorphism
from inverse elements onto the regular points (`inverseHomeomorph`).

For $q(z)=(z-c)^n$, $n>0$, let $R$ denote the clockwise rotation through
$2\pi/n$ about $c$. Begin with an inverse germ $u$ of value $x\ne c$.
[BridgeCyclic](../../TDCSG/Continuation/BridgeCyclic.lean) proves that
every continued inverse over a loop equals $R^k\circ u$ as a **whole germ**
for a unique $0\le k<n$. Indeed the ratio of the final and initial
displacements from $c$ is an $n$th root of unity. Equality of the values
then determines the inverse germs. Every $k$ occurs by moving the value
along $c+e^{-2\pi i kt/n}(x-c)$ and taking the local inverse there.
Projection gives a loop avoiding zero. For either disk center and $x$
inside its disk, the rotation is a strict motion (`strict_loop`).
For $n>1$, taking $k=1$ changes the value, excluding every pullback on
the base (`changing_loop`).

Finally, for an observable $f$ holomorphic on the disk, the initial germ
$f\circ u$ continues to $f\circ R^k\circ u$ along that loop whenever
the moving inverse value stays inside the disk. This follows from
continuity of local postcomposition and uniqueness. The final germ agrees
with the initial one exactly when $f\circ R^k=f$ near $x$, since the
initial inverse is locally invertible. Testing the generator suffices for
all loops by the identity theorem on the disk and iteration.
[BridgeObservable](../../TDCSG/Continuation/BridgeObservable.lean) proves
`Element.observe_unique`, `Inverts.observe_turn_iff` and `Cyclic.returns_iff`.
