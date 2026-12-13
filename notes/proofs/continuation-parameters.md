# Continuation along parameter paths

Authors Eric Vergo and OpenAI GPT-6.3 Astra

For a fixed labelled word of disk rotations, the strict domain in
(parameter, seed) space is open, the weak domain is closed, and a frontier
point of the strict domain has an exact prefix contact. A closed path
returning all physical disk data returns the affine word and its transported
germs. A continuously chosen spin or analytic square root can change sign.

## Disk tests and disappearance

[Parameter](../../TDCSG/Continuation/Parameter.lean) allows any parameter
space and continuously varying centres c, real radii r and unit complex
multipliers u. The formula for a step at x is c + u(x − c). Each prefix P
is an affine isometry. The next strict test is

    |x − P⁻¹(c)| < r.

Replace < by ≤ for the closed convention. Both the prefix and its inverse
are jointly continuous in parameters and spatial coordinate. Thus strict
validity persists locally even for moving seeds. For a compact parameter
path and a common seed the tube lemma gives a uniform neighborhood.
The proof of the contact condition uses both conventions. Equality alone
need not imply a crossing, since a path can touch and turn back.

[ParameterDisks](../../TDCSG/Continuation/ParameterDisks.lean) includes
moving pairs with independent radii and integer orders, and identifies
the normalized equal-order specialization with the project's word and
validity functions. For the word A then B from the left centre, the
second test compares the right radius directly with the centre separation.
At orders (3,5), centres (−1,1) and left radius 1 the weak transition is
at right radius 2. The strict test requires more than 2. The turn at the
left centre is stationary but still has its own test.

Coincident centres require no division. A negative radius admits no step,
a zero radius admits no strict step, and a zero spin gives an identity
permutation. The continuously normalized spin family excludes zero because
u/|u| has distinct radial limits. Word evaluation stays well defined at
unit slope. There the word is either a translation without a fixed point
or the identity. Otherwise the sole fixed point is the continuous
expression b/(1 − u) for the word z ↦ uz + b. Thus two isolated fixed
points of one labelled affine word cannot be permuted around a singularity.

## Three kinds of return

1. The affine formula and its inverse return whenever the labelled physical
   data agree. Active transport along a path also requires the inequalities
   throughout the path. The global formula remains available for evaluation
   when strict transport fails. For an analytic germ at the seed, pullback
   along the inverse is independent of its representative and returns by
   equality of the inverse formulas.
2. With t going from 0 to π, use the unit spin exp(−it) and physical
   multiplier exp(−2it). All seeds at distance less than one from the fixed
   centre stay strict. The affine action returns while the lift goes from
   the identity matrix to its negative. The phase path is the normalized
   lift selected in [SpinPath](../../TDCSG/Family/SpinPath.lean).
3. Let a moving disk centre c(t) follow the same unit circle exp(−2it).
   As a function of that parameter, take a square root near c(t) by

       f_t(z) = exp(−it) exp(log(z / c(t)) / 2).

   The logarithm is taken near one. At nearby parameters the two local
   formulas agree as germs. Their squares agree, and continuity rules out
   opposite signs near the common centre. The initial and final germs at
   one differ already in value. This is genuine analytic continuation
   of an extra observable of the centre. A word acting on a spatial germ
   by affine pullback is governed by item 1. The distinction is proved
   in [ParameterGerm](../../TDCSG/Continuation/ParameterGerm.lean).

Replay with `lake build TDCSG.Continuation.ParameterGerm`. The relevant
theorems in `TDCSG.Continuation.DiskFamily` include `tests_iff`,
`frontier_contact`, `tube`, `return_of_data`, `fixed_branch`, `pair_crossing`,
`revolution_loop`, `transport_return`, `branch_continuation` and
`branch_change`.
