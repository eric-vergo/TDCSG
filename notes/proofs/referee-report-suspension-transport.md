# Referee report on chord transport and the two golden tori

Eric Vergo and OpenAI GPT-6.3 Astra

**Verdict.** I found no mathematical gap in [the account](../suspension.md)
of the two golden returns, their clocks or their comparison with
analytic continuation. The [split-chord argument](../../TDCSG/Suspension/Split.lean)
also establishes the algebraicity implication at arbitrary order under
the stated affine and finite-word hypotheses.

## Endpoints and costs

I checked [the itinerary table](suspension-itinerary.md) against
`five_contacts` and `ten_contacts`. As a separate numerical check, I
applied the stated complex rotations about $-1,1$ to both endpoints of
each branch. All twelve contact strings and displacements agreed at
tolerance $10^{-13}$. The exact certificates in Lean supply the proof.

* At the first switch both words have the same global translation
  and full cost. The contact lists differ. At the fivefold wrap the
  middle word has slack but lands at the excluded right endpoint.
  Choosing the third word gives the included left endpoint.
* Each affine prefix preserves distinctness, so strict convexity
  gives strict tests in each open branch. Concatenation takes the
  maximum with the second cost evaluated at the first endpoint.
  This bounds the infimum over realizations of the same motion from
  above. A contact alone gives no corresponding lower bound.

For an affine irrational return, remove the phase under consideration
before passing to the closure of the finite union of validity sets.
One word then agrees with the required translation both there and
at a distinct phase. This excludes accidental one-point agreement.
The wrapping branch runs backwards for the second cover. The ratio
$(1-τ)/τ$ is positive and irrational, and each cover uses at most
the size of the original library. In the other direction the union
of the first library and the inverses of the second has size at most
$2M$. The argument needs a nonzero affine span. General injective
placements in Theorem 1 need not satisfy this hypothesis.

## Clocks and the obstruction

In [the torus calculation](suspension-torus.md) the cover acts on
the flow vector by $(-5β+2,1)=(α,1)$. Its kernel consists
of the five horizontal fifths. A continuous map over this covering
is determined by the image of zero, and distinct marks have distinct
images. This accounts for exactly one marked preimage per mark.

The letter section shifts the phase by $-bx$ in flow time. Its hit
equation gives $t=n(a+bτ)+b(x-y)$ for $y=\{x+nτ\}$. The floor
formula follows even when the new phase vanishes. The speed
correction is $M_5/M_{10}$, while the integral bottom row at equal
times would require its reciprocal. Irrationality then forces the
impossible equation $19c=34$. This rules out integral linear maps.
The disk obstruction allows arbitrary target functions but requires
the specified projection. The two fixed points force forward
invariance of one fiber. Finite order supplies inverse invariance,
contradicting the image of the next phase $β$.

For [signed induction](suspension-induction.md) the target excludes
its right endpoint. At the forward tie $u=α$ for step $β$ the time
is three. At the backward tie $u=1-α$ it is four. Both land at zero.
The nested return proof excludes earlier hits at each level.
The cubic scales describe interval lengths and give no conclusion
about similarity of the planar boundaries.

## Analytic comparison

In [the analytic argument](suspension-analytic.md) the full lattice
has dense transverse image. The actual return vectors stay bounded
because the two chord coordinates lie in one bounded interval.
The real-linear development has the claimed periods. An entire
development would have bounded periodic derivative and incompatible
horizontal and vertical increments.

The comparison uses strict cost and a separate plane path. The
coefficient and branch tests assume a lift to the proposed endpoint.
The loop test needs only the first successful route, since splitting
the lifted loop supplies the other route. Cancellation of the outer
function in the branch test uses local injectivity at the common
value. The logarithm application is a written consequence. A torus
loop can change the plane base, so it gives no automatic test of
branch change at one base.

## Compiled checks

A fresh downstream file with only `import TDCSG` compiled without
diagnostics. Its ten examples included the marked fiber, both induction
ties, the gap for actual list lengths, the strict cost comparison, the
wrap convention, constancy from two periods and nonvanishing of positive
return displacements. I built the tenfold affine witness from its three
words and applied `AffineReturn.isAlgebraic_criticalRadius`. I also
passed an arbitrary critical split chord through the reverse construction
and applied the same corollary. For 64 public declarations inspected
with `#print axioms`, the only dependencies reported were `propext`,
`Classical.choice` and `Quot.sound`. These are downstream checks of the
compiled library. I did not rebuild dependencies or verify external
references.
