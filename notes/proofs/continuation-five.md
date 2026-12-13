# Fivefold strict orbits

Authors Eric Vergo and OpenAI GPT-6.3 Astra

Let S = 2√(4 − √5), q = i tan(π/5) and N be the five rotations of q about −1
together with their negatives. The target statement is

    {x in openUnion S | closure (strictOrbit 5 S x) ≠ closedUnion S} = N,
    |N| = 8.

The outer rim is the closed union minus the open union.

## Exact certificate

The files [Five](../../TDCSG/Continuation/Five.lean) and
[FiveExit](../../TDCSG/Continuation/FiveExit.lean) prove the statement and
identify a one-turn exit. Run `lake build TDCSG.Continuation.FiveExit` to replay
the proof with the [triangle checker](../../TDCSG/Supercritical/FiveCover.lean).
The checker evaluates integer tests by kernel reduction.

Write A and B for clockwise turns about −1 and +1, respectively. Read words
left to right. With L = −1, O = 0 and Q = q, concatenate two vertex names to
denote their midpoint.

| Seeds at triangle vertices | Word |
|---|---|
| L, LO, LQ | B⁻¹ A⁻¹ B⁻¹ A B A |
| LO, O, OQ | empty |
| LQ, OQ, Q | B A B A⁻¹ B⁻¹ A⁻¹ B⁻¹ |
| LO, LQ, OQ | B⁻¹ A⁻¹ B⁻¹ |

The checker doubles all coordinates and represents each result in the basis
1, ζ, ζ², ζ³ for ζ = exp(2πi/5). The squared disk radius becomes 80 − 32φ,
where φ = (1 + √5)/2. At every listed seed except Q all disk tests already
pass at squared radius 79 − 32φ. The final doubled norm is at most one.
Convex combinations of seeds satisfy the same tests at the corresponding
convex combination of *radii*. This follows from affinity of each prefix
and the triangle inequality. Equality with the full radius can occur only
at Q. The final target is closed, so equality there is harmless.

At Q the first turn fits at radius two. After the second turn all remaining
turns pass at the smaller bound. Precisely the second test is tight.
The strict orbit of Q is N, by taking the union of the orbits just below S.
The tail reaches the half-unit ball whose strict closures fill the whole
union. To see this, each such closure contains the ball and hence a generic
seed with equal full and strict orbits. Strict moves preserve the closure,
and the generic seed has dense full orbit. Thus A(B(Q)) cannot belong to N.
Even a different strict word reaching this same endpoint from B(Q) is
impossible. The legal single letter A therefore attains the infimum S over
all representatives of A at B(Q).

## Exhaustion

Each open seed descends at some smaller radius to the open union at radius
two. There its finite orbit has a representative in triangle LOQ up to
negation and complex conjugation. Both symmetries preserve N and the target.
Unless the original seed belongs to N the representative differs from Q,
so the checker gives strict reachability of the half-unit ball. The eight
exceptions are isolated. On the outer rim neither turn is strict, so the
strict orbit is a singleton. The existing full-orbit endpoint theorem gives
density everywhere in the closed union, including N and the outer rim.

The Lean statements are `five_exceptional_set`, `fiveNecklace_ncard`,
`five_closed_comparison`, `strictOrbit_outside_openUnion`, `five_exit_radius`,
`five_exit_not_strict`, `five_exit_dense` and `five_nearby_dense` in
`TDCSG.Continuation`.
