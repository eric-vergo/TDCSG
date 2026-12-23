# Referee report on continuation domains, costs and experiments

Authors Eric Vergo and OpenAI GPT-6.3 Astra

Independent reviewer model — OpenAI GPT-6.3 Astra, in a separate agent session.

**Verdict.** I found no mathematical gap in the reviewed domain and cost results.
I compared the [paper](../algebraic-continuation.md), especially §§1–3, 5–6, 8
and the experiments in §9, with the Lean declarations and their proof arguments.
The missed infimum examples leave the case of two finite-order rotations open.
The finite searches provide computational evidence conditional on the code and
arithmetic. Their output is separate from the kernel proofs in
[Experiments](../../TDCSG/Continuation/Experiments.lean).

## Definitions and boundary cases

1. In [Cost](../../TDCSG/Continuation/Cost.lean) the empty word is free
   and the tail is evaluated at the actual image of the first step.
   [Radius](../../TDCSG/Continuation/Radius.lean) minimizes over equality
   of functions on the plane. An unrepresented function has infinite cost.
   [Endpoint](../../TDCSG/Continuation/RadiusEndpoint.lean) instead tests
   equality at the seed. Its separation argument needs a positive gap for
   moving letters. The disk system supplies this because the alphabet is
   finite and every zero-cost letter fixes the seed.
2. At positive radius, strict activation is a strict infimum comparison.
   At nonnegative radius, a weak comparison gives witnesses at all larger
   radii. [Attainment](../../TDCSG/Continuation/Attainment.lean) uses the
   finite closed orbit to exclude a first newly admitted step uniformly
   over words. The proof works for a prescribed label. Applying the gap
   to an endpoint witness also gives the endpoint conclusion in the paper.
3. [Patch](../../TDCSG/Continuation/RadiusPatch.lean) places the word
   quantifier outside the ball quantifier. For positive ball radius $d$
   and nonidentity label the cost bound is $r-d$, including equality.
   [Switching](../../TDCSG/Continuation/RadiusSwitch.lean) handles the
   only possible left contact at $r-1$ on the real axis. Its image has
   positive real part even when $r=4$. Both points pass the right test
   strictly. Compactness enlarges the ball for the same label, while the
   first letter rules out every single word on that larger ball.
4. [The grid](../../TDCSG/Continuation/CostExample.lean) uses variable
   vertical costs. The [tangency example](../../TDCSG/Continuation/Tangent.lean)
   uses genuine distances to zero and one. The left multiplier has infinite
   order, so no integer power reaches the required multiplier $-1$. At
   $9/10$ the right disk is inaccessible and the target lies off the seed
   circle. The four conjugated turns cancel the trial center globally.
   I recomputed the four rows of [trial values](continuation-tangency.md)
   and checked the role of the exact inequalities in
   [TangentPath](../../TDCSG/Continuation/TangentPath.lean). Every larger
   bound admits a word with every prefix image of the seed inside $B(0,2)$.
   The [reflection variant](../../TDCSG/Continuation/TangentReflections.lean)
   preserves the obstruction for arbitrary words as well as simulating
   the upper witnesses. Two of its finite-order letters reverse orientation.

## Fullness and exact domains

1. [Full](../../TDCSG/Continuation/GermFullness.lean) quantifies over
   preconnected subsets of the endpoint overlap meeting the strict domain.
   This tests precisely the components in the statement. Completeness
   chooses both neighborhoods before quantifying over labels. For positive
   radii the two properties agree. The [lens bound](../../TDCSG/Continuation/RadiusLens.lean)
   excludes a return even at the secant because the two tests are open.
   The [short words](../../TDCSG/Continuation/RadiusShort.lean) give
   [fullness](../../TDCSG/Continuation/RadiusLow.lean) for every $n\ge5$
   there, without any uniqueness assumption on the two-block expression.
2. [Common translations](../../TDCSG/Continuation/CommonTranslations.lean)
   choose one nonzero displacement before the direction and seed. The
   compactness argument uses one auxiliary label at both nearby seeds.
   The [walk](../../TDCSG/Continuation/AttainmentWalk.lean) controls the
   deviation independently of coefficient size. The integer span in
   [AttainmentLattice](../../TDCSG/Continuation/AttainmentLattice.lean)
   is closed under both slopes. [Recentering](../../TDCSG/Continuation/AttainmentRecenter.lean)
   checks the shifted source for backward steps and cancels the accumulated
   correction as a global map. [Descent](../../TDCSG/Continuation/AttainmentTransfer.lean)
   conjugates by separate endpoint paths. The independent
   [normal form](../../TDCSG/Continuation/NormalForm.lean) gives
   [closed attainment](../../TDCSG/Continuation/AttainmentUpper.lean)
   for $n\ge4$ and $r\ge8n+21$, including equality.
3. In [the classification](../../TDCSG/Continuation/FullClassification.lean)
   equal admissible orders mean $n=5$ or $n\ge7$. Above the secant, fullness
   forces strict density and $r>2$. A finite set of directions and a compact
   ball give a common smaller radius for the
   [contracting sequence](../../TDCSG/Continuation/AttainmentContraction.lean)
   of distinct reachable points. Maximizing the continuous seed threshold
   on $K_2$ then gives a uniform upper bound strictly below $r$. Descent
   applies at the maximum of that bound and two. This proves the strict
   inequality $T<r$. The converse uses the
   [exact endpoint construction](../../TDCSG/Continuation/AttainmentExact.lean).
4. The [triangle certificate](../../TDCSG/Supercritical/FiveCover.lean)
   uses ordinary kernel reduction and interpolates radii along with
   seeds. Equality is allowed only at the upper corner. I checked the
   four words against the [fivefold note](continuation-five.md), the
   [exit](../../TDCSG/Continuation/FiveExit.lean), the newly exposed
   necklace geometry, the dense generic seeds in CoreTransfer and inverse
   frames in CollisionIsolation. The [eight exceptions](../../TDCSG/Continuation/Five.lean)
   concern open seeds. Outside the open union the strict orbit is a singleton.
   At the fivefold threshold, a represented nonidentity label has the
   closed endpoint criterion throughout the closed union. Strict activation
   requires both interior endpoints and matching necklace membership.
   For two necklace endpoints the [primitive loop](../../TDCSG/Continuation/FiveExact.lean)
   adjusts the slope while fixing the desired endpoint. Together these
   determine the entire affine function. The identity remains available
   everywhere by the empty word.

## Independent checks

Direct Lean with `-DautoImplicit=false` and `import TDCSG.Continuation`
accepted 15 fresh examples against the compiled modules. They exercised
fullness at the fivefold lower endpoint and its failure at the upper one,
the order-seven middle and upper ranges, switching at four, both necklace
membership cases, closed attainment at the fivefold threshold and at
order four with radius 53, an unrepresented label, and both tangency
systems. They also checked the ten-point strict orbit at the order-six
outer radius and its inverse exit. The forward exit theorem excludes six.
Eleven sampled `#print axioms` checks, including the classification,
switching, fivefold domains and both tangency obstructions, reported only
`propext`, `Classical.choice` and `Quot.sound`. I relied on the imported
critical, supercritical and analytic results and did not independently
rebuild or replay the entire library.

I compiled Ball and Field in an isolated directory, ran
[the Lean runner](../../scripts/continuation/ContinuationExperiments.lean) and compared
all 27 lines byte for byte with the [published table](continuation-experiments.md).
The key combines endpoint and slope at a fixed seed. Updating a separate
layer respects the length bound. A cheaper or equal earlier path dominates
every extension of a discarded path. Equality of reduced coefficients
detects contact, and a failed order comparison aborts the run.

For order ten I also used a separate arbitrary-precision integer calculation.
I multiplied directly by $ζ$ and $ζ^{-1}$ using
$ζ^4=ζ^3-ζ^2+ζ-1$. For coefficients $(a,b,c,d)$ put
$p=ab+bc+cd$ and $q=ac+bd-ad$. Twice the squared norm is

$$
 2(a^2+b^2+c^2+d^2)+p-q+(p+q)\sqrt5.
$$

Comparing opposite-sign terms by squaring avoids trigonometric tables.
Expanding **all** known motions at each length with squared ceiling three
gave 1494, 7386 and 32842 motions through lengths 12, 24 and 48.
There were 136 first improvements and 20 successive improvements.
The specified motion's doubled squared costs were $122-52\sqrt5$,
$108-46\sqrt5$ and $412-182\sqrt5$, agreeing with the table.
For each of the 20 targets I then closed the strict reverse search on
points alone at its length-48 cost. Every search exhausted 520 points
with four boundary incidences and excluded zero. Since reversal preserves
the cost, even a cheaper word with another slope is excluded. This
independent calculation checks the order-ten claim through length 48
and the reverse exclusions. The length-96 comparison and the other
orders were checked by rerunning the supplied program.
