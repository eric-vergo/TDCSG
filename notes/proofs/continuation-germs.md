# Affine transport and analytic continuation

Authors: Eric Vergo and OpenAI GPT-6.3 Astra.

## Statements

Fix a positive order $n$. A strict path at radius $r$ uses each rotation in the
interior of its disk. Retain its global affine map and its source. If the source
is $x$ and the target is $y$, the map is $a(z)=y+u(z-x)$ with $u^n=1$.

1. Strict motions form a groupoid. They act by isomorphisms on holomorphic
   germs. A germ has path-independent transport exactly when all source loops
   fix it. Its Taylor coefficient of degree $k$ transforms by $u^{-k}$.
2. For $n=5$, put $q=i\tan(\pi/5)$. In execution order, the left then right
   rotations give $q\mapsto-q\mapsto q$. The word is legal on closed disks
   exactly for $r\ge\sqrt5-1$. It is strict exactly for $r>\sqrt5-1$.
   In that strict range, a germ at $q$ has path-independent transport precisely
   when all its nonzero coefficients have degree divisible by five.
3. Let $f$ be invariant under both rotations on their open disks and analytic
   on a neighborhood of each point of $D$. If a strict motion $a$ is realized
   at $x$, then $f\circ a=f$ on every connected subset of $D\cap a^{-1}D$
   containing $x$.

## Why the statements hold

A finite strict path has some smaller closed radius that works for every step.
Concatenation uses the larger of the two smaller radii. Reversal is legal at
the same radius because the distance to each center is preserved and an
inverse turn can be made by $n-1$ forward turns. Equal affine maps have equal
slopes, as seen by evaluating them at $x+1$. This identifies the arrows with
the active global maps at smaller radii. At positive $r$ these are exactly the
maps of realization radius below $r$, whether or not the infimum is attained.
See [GermMotion](../../TDCSG/Continuation/GermMotion.lean) and
[GermRadius](../../TDCSG/Continuation/GermRadius.lean).

A [holomorphic germ](../../TDCSG/Continuation/Germ.lean) is a Mathlib
function germ for the neighborhood filter with an analytic representative.
Precomposition by $z\mapsto x+u^{-1}(z-y)$ preserves eventual equality
because this map tends to $x$ at $y$. Inverse maps compose in reverse order,
so transport composes in execution order. Comparing a loop with the empty path
gives necessity of loop invariance. For sufficiency, follow one path by the
reverse of another and then cancel the reverse by transport back.

[Taylor uniqueness](../../TDCSG/Continuation/GermTaylor.lean) makes the
coefficients independent of the representative. Substituting the inverse
affine coordinate into the convergent expansion multiplies the $k$th term
by $u^{-k}$. Equal coefficients give equal germs by uniqueness of the sum.
Thus a loop fixes the germ precisely when $u^k=1$ at every nonzero term.
One primitive loop of order $n$ forces degrees divisible by $n$, and this
condition suffices for every loop because all slopes are $n$th roots of unity.

At the [fivefold corner](../../TDCSG/Continuation/Holonomy.lean), the two
step distances both equal $\sec(\pi/5)=\sqrt5-1$. The composite derivative
is $\exp(-2\pi i/5)^2$, primitive since two and five are coprime.
The polynomial $(z-q)^5$ gives a nonconstant fixed germ. The entire function
$z-q$ gives a germ moved by this loop. Its ordinary analytic continuation
along a path in the plane remains the germ of the same entire function.
Affine transport changes coordinates at each step, so these two statements
are consistent.

For the [identity theorem](../../TDCSG/Continuation/AnalyticInvariant.lean),
continuity of each affine prefix keeps the next turn legal in a neighborhood
of the seed. Generator invariance there gives equality of the two germs.
The identity theorem for analytic functions on a preconnected set extends
their equality throughout the stated overlap. This does not extend the
domain on which a strict word realizes the motion.

## What loop tests and local charts detect

A [transcendental seed](../../TDCSG/Continuation/HolonomyExtension.lean)
has no nonidentity loop. Indeed, a loop has the form $z\mapsto uz+b$ with
both coefficients algebraic, so $u\ne 1$ would imply $x=b/(1-u)$ algebraic.
Hence every germ there is path independent. At the outer radius
$S=\texttt{necklaceRadius}\ 5$, a strict orbit of zero is dense in the disk
union. An invariant is constant on this orbit. Continuity at any point of its
closure forces the same value there. Therefore a nonconstant germ at a
transcendental point in the open union passes every loop test and still has
no invariant analytic extension to the union.

Let $\Omega$ be the open union. For a global map $g$, let $D_g$ consist of
all seeds admitting a strict word for $g$. Its [openness](../../TDCSG/Continuation/GermDomain.lean)
follows from continuity of each finite word's cost. The
[motion space](../../TDCSG/Continuation/GermSpace.lean) is the disjoint union
of the $D_g\cap\Omega$ with the projection to the source. The label is
discrete. On each sheet projection is an open embedding, so the map is locally
a homeomorphism. It is a covering exactly when the set of available labels
is locally constant. For necessity, lift paths from a given label. The lifted
label is constant and path components of $\Omega$ are open. Conversely,
a neighborhood with a fixed set of labels is evenly covered by the associated
sections. These [sheet arguments](../../TDCSG/Continuation/GermSheets.lean)
apply to any locally path connected base.

For order five and $r>1$ the open union is path connected. The left turn $A$
is available at $-1$. At the real point $r$ its image has distance $r+1$
from the left center and squared distance $(r+1)^2-4\operatorname{Re}A(r)$
from the right center. As $\cos(2\pi/5)\le1/2$, both distances exceed $r$.
Every active word starting in the union ends in the closed union, so the
label $A$ disappears. This proves failure of covering.

## Extension with both endpoints in the open union

[Fullness](../../TDCSG/Continuation/GermFullness.lean) requires $D_g$ to
contain every connected piece of $\Omega\cap g^{-1}\Omega$ that it meets.
Equivalently $D_g$ is relatively closed on this overlap. Equivalently, at
each $x,y\in\Omega$ there are neighborhoods $U,V$ such that every motion
realized at some $z\in U$ with $g(z)\in V$ is realized throughout $U$.
The word realizing the label may vary with the source.

Indeed, relative closedness and openness imply fullness by connectedness.
For the uniform extension property choose balls about $x,y$ of common
radius $d$ with the source ball and the triple target ball in $\Omega$.
An isometry taking one source point into the target ball sends the whole
source ball into the triple target ball by the triangle inequality. Apply
fullness to the source ball. Finally, at a limit point $x$ of $D_g$ with
both $x,g(x)$ in the open union, use the uniform neighborhoods for this
pair. Continuity of $g$ provides a nearby realization with image in the
target neighborhood. The extension property then includes $x$.

At $S$ the [exit turn](../../TDCSG/Continuation/GermFiveExit.lean) violates
relative closedness. Its source is the necklace vertex $B(q)$ on the left
boundary. Its target has a dense strict orbit and so lies in the open union,
since exterior points have singleton strict orbits. The source is approached
from the open left disk, but no strict word realizes the same turn there.
Consequently both fullness and uniform extension fail at $S$.

## Analytic elements

The [space of holomorphic germs](../../TDCSG/Continuation/AnalyticSpace.lean)
uses a different topology. An open set containing a germ of $f$ at $x$ must
contain the germs of $f$ at all sufficiently close points. This condition
does not depend on the representative since agreement on a neighborhood
implies agreement of the germs throughout that neighborhood.

Projection to the plane is open and continuous. The germs of a fixed
representative over an open disk give an open section. These charts cover
the space and have identity coordinate changes. Elements at different
points are separated by projecting to the plane. At the same point,
choose a disk on which both representatives are analytic. If their sheets
meet anywhere on the disk, the identity theorem makes them agree
throughout the disk, including at the original point. This proves Hausdorff
separation. The [complex charts](../../TDCSG/Continuation/AnalyticSurface.lean)
give Lean instances of `ChartedSpace ℂ` and `IsManifold 𝓘(ℂ, ℂ) ω`. Every
connected open family is a Riemann surface, including each connected
component. The full space is not separable because distinct constant
functions give uncountably many disjoint nonempty open sheets.

[Second countability](../../TDCSG/Continuation/AnalyticCountable.lean)
on a connected family follows by taking sections over a countable basis
of connected open sets in the plane. Sections over the same basic set
that meet anywhere agree everywhere. A fixed sheet meets only countably
many sheets over that basic set, since their intersections pull back to
disjoint nonempty open subsets of a separable plane domain. Thus only
countably many sheets can be reached by finite chains of intersections
starting from a given sheet. Their union is both open and closed in the
family and therefore covers it.

The [covering criterion](../../TDCSG/Continuation/AnalyticCover.lean)
requires a common connected open neighborhood at each base point such
that **every** element above the neighborhood extends over the entire
neighborhood within the chosen open family. By uniqueness of lifts,
sections agreeing once agree throughout. Choosing one extension through
each element of the central fiber therefore enumerates every fiber without
repetition, and the resulting open sections give a trivialization. On a
simply connected open domain a covering gives a unique continuous section
through each chosen element.

[Evaluating a section](../../TDCSG/Continuation/AnalyticSection.lean) at
each base point gives a holomorphic function. In a chart, continuity
forces the section locally to consist of germs of the chart representative.
In particular the full projection is not a covering of the plane. Otherwise
a global section through the germ of $1/z$ at one would give an entire
function $f$ with $zf(z)=1$ near one. By the identity theorem the same
equation would hold at zero.

Uniqueness alone needs no covering assumption. Any two continuous lifts
of a path with a common initial element agree, since their equality locus
is open by local injectivity and closed by Hausdorff separation. In
particular the ordinary lift of a loop through the germ of an entire
function returns that germ. This applies to $z-q$ even though the affine
two-turn transport moves its germ at $q$.

## Analytic hull and rigidity

For $n=5$ or $n\ge7$ and $r>\sec(\pi/n)$, a real analytic invariant on
$\Omega$ with values in any real normed space is constant. In particular
[rigidity](../../TDCSG/Continuation/AnalyticRigidity.lean) holds for
holomorphic functions and real-valued harmonic functions, by restriction
of scalars and real analyticity of harmonic functions, respectively.

The [hull](../../TDCSG/Continuation/AnalyticHull.lean) starts from strict
maps and closes under composition, inverse and extension along connected
open overlaps. The labels remain global words. Invariance under the hull
holds as equality of germs. Composition and inversion preserve eventual
equality by continuity, and extension follows from the identity theorem.
Under fullness, induction on the same rules gives strict realizations.

Write $L=-1$, $u=\exp(2\pi i/n)$, $q=i\tan(\pi/n)$, $p=-q$,
$d=p-L$ and $t=2(u-1)$. A [period](../../TDCSG/Continuation/AnalyticPeriods.lean)
here means a translation realized in the hull everywhere that its source
and target lie in the left disk. The word $B$ followed by $A^{-1}$ is
realized at $p$ and has displacement $t$. Its target is again in the left
disk. The overlap of the disk with its translate is convex, so $t$ is a
period. [Conjugation and inversion](../../TDCSG/Continuation/AnalyticTranslation.lean)
give all rotated periods and their negatives. If $x,x+s,x+s+s'$ all lie
in the left disk, the periods $s,s'$ give the period $s+s'$ by composition
at $x$ and extension across the two-disk overlap for the sum.

The key [triangle calculation](../../TDCSG/Continuation/AnalyticContraction.lean)
uses $u d=q-L$, hence $(u+1)d=2$ and $d+t=u^2d$. In coordinates centered
at $L$, take the triangle $d,d+t,d+t+vt$.

* For $n=5$, use $v=u^2$. The last vertex is $u^4d$.
* For $n\ge7$, use $v=-u^{-1}$. The last vertex is
  $(u^2-u+u^{-1})d$. Its squared scale factor is
  $1+4(\operatorname{Im}u)^2(1-2\operatorname{Re}u)\le1$, because
  $|1-u^{-1}|<1$.

In both cases $0<|1+v|<1$ and all vertices lie at distance at most
$|d|=\sec(\pi/n)$ from the center. Multiplying the triangle by $(1+v)^k$
keeps it in the disk. The addition rule now proves inductively that
$(1+v)^k t$ is a nonzero period for every $k$. Thus the periods are
arbitrarily small.

For [density](../../TDCSG/Continuation/AnalyticApproach.lean), take a
small period of length $a$ and rotate it at each step as close as possible
to the direction toward the center. While the distance $D$ is at least
$2a$, the next squared distance is at most $D^2-Da+a^2\le D^2-a^2$.
The walk stays inside and reaches distance less than $2a$. Adding its
steps gives one period. From two points $x,y$ in the disk, subtract the
periods of these two walks. The resulting displacement takes $x$ within
$4a$ of $y$. Choosing $4a$ below the distance from $y$ to the boundary
makes the last addition legal.

[Reflection](../../TDCSG/Continuation/AnalyticHullDensity.lean) exchanges
the disks, so every open seed can approach zero by hull translations.
Continuity at zero proves constancy. Under fullness these translations
are strict. Then [every strict orbit](../../TDCSG/Continuation/AnalyticDensity.lean)
from the open union is dense in the closed union. Indeed, its closure
contains zero and is invariant under strict turns, and the strict orbit
of zero approaches both disks. This forces $r>2$ since the left center
would otherwise have singleton strict orbit.
