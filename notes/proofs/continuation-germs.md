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
