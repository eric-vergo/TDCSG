# Independent referee report on analytic continuation

Authors Eric Vergo and OpenAI GPT-6.3 Astra

**Role and verdict.** I reviewed the analytic results independently of the
agents who wrote the Lean proofs. I found no blocking mathematical defect in
the reviewed results. The [paper](../algebraic-continuation.md) distinguishes
legal changes of word, analytic identities and ordinary continuation of a
function element. These distinctions are essential even at order five.

## Statement and proof checks

1. **Transport.** In [GermMotion](../../TDCSG/Continuation/GermMotion.lean)
   a slope and two endpoints specify a global map. A reachable frame at a
   smaller radius witnesses legality. For positive order,
   `strict_active_iff_motion` connects frames to actual words.
   [GermTaylor](../../TDCSG/Continuation/GermTaylor.lean) recovers scalar
   coefficients from convergent expansions of neighborhood germs. The inverse
   coordinate explains the negative exponent. The primitive loop test is
   sufficient because every loop slope is an $n$th root of unity. At the upper
   corner of the inner fivefold lens the two tests are strict precisely above
   $\sqrt5-1$. A transcendental seed has trivial stabilizer, yet at the outer
   threshold a nonconstant germ there in the open union cannot extend as an
   invariant. The obstruction concerns invariance, even for entire polynomials.

2. **Completeness and the hull.** In
   [GermFullness](../../TDCSG/Continuation/GermFullness.lean) the neighborhoods
   precede the quantifier over labels. They can be shrunk inside the open union.
   Relative closedness is tested only where both endpoints lie in that union.
   For positive radii and admissible equal orders ($5$ or at least $7$),
   `complete_iff` includes the lower threshold and excludes the upper one.
   Failure of the motion projection to be a covering for order five and
   $r>1$ is compatible with completeness. A covering would keep all labels
   available along each path, even when a label takes its endpoint outside
   the disk union.

3. **Rigidity.** The inductive [hull](../../TDCSG/Continuation/AnalyticHull.lean)
   retains a global word, and `Invariant.hull` gives equality on a neighborhood.
   The period addition rule requires three successive points in the disk.
   The contraction and approximation arguments supply such points. An empty
   overlap could satisfy the period definition vacuously, but cannot supply
   one of these steps. Above the secant bound, for the same admissible orders,
   approaching zero suffices for real analytic rigidity with values in any
   real normed space. The exact [hull formula](../../TDCSG/Continuation/AnalyticHullExact.lean)
   additionally uses recentering to recover the prescribed label. The identity
   is allowed everywhere. Every other label requires representation and both
   interior endpoints. The strict-domain conclusion needs a separate argument,
   as the necklace exit illustrates.

4. **Surfaces and monodromy.** The topology of analytic elements uses nearby
   germs of representatives. Separation uses the identity theorem on a disk.
   In [AnalyticSurface](../../TDCSG/Continuation/AnalyticSurface.lean) charts
   are restrictions of the base map and transition maps are locally the
   identity. The countability argument uses connectedness and countably many
   neighbors of each basic chart. It applies to each open connected family,
   including the component of a given element. The full space is nonseparable.
   The [covering criterion](../../TDCSG/Continuation/AnalyticCover.lean)
   requires extension inside the family of every element over the common
   neighborhood. The simply connected section theorem assumes a covering
   and a chosen starting element. Uniqueness of lifts alone supplies no
   existence theorem. The reciprocal at one obstructs a covering of the plane
   by the full space.

5. **Parameters.** Strict openness, weak closedness, frontier contact and
   the uniform neighborhood hold for a fixed labelled word. Returning
   physical data gives equality of the affine formulas and spatial pullbacks
   even without legal intermediate steps. In [ParameterGerm](../../TDCSG/Continuation/ParameterGerm.lean)
   the square root is an extra observable. Equality of neighboring germs
   follows from equal squares and local exclusion of opposite signs. Its
   change of sign does not require any change in the endpoint affine formula.

## Verification and limits

I checked public imports for all `Analytic*`, `Germ*`, `Holonomy*` and
`Parameter*` modules through `TDCSG.Continuation` and `TDCSG`. Using direct
Lean with the project's compiled search path, a temporary file importing
only `TDCSG` passed ten fresh examples without diagnostics. They checked
component membership and manifold structure, vanishing of the third
coefficient at the fivefold corner under path independence, preservation of
the fifth coefficient, the strict upper bound from completeness, order-seven
rigidity and the exterior hull, continuity of the moving square-root elements,
failure of the fivefold motion covering, the strict mixed-order crossing,
and recovery of a holomorphic representative through a chosen element by
combining `unique_section` with `section_analytic`.

This review used the built library. It did not rebuild the project, replay
all kernels, rerun the experimental searches or independently rederive the
supercritical orbit theorems. The low-radius quotient argument remains a
written proof. Its inverse roots are local on chart overlaps. The
[research questions](../planning/continuation-directions.md) about which marked
surfaces arise from invariants, continuation within the open disk union,
and monodromy of varying quotient coordinates remain open here.
