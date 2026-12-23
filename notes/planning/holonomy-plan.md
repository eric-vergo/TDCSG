# Analytic continuation, disk motions and holonomy

Eric Vergo and OpenAI GPT-6.3 Astra

When does analytic continuation of a germ along a path admit an algebraic
realization? The answer must specify which changes of centre are allowed,
which germ is transported and whether agreement is required all along the
path or only after returning to its starting point.

## Research plan

1. Compare strict disk words, their analytic hull and Taylor recentering.
   State the implications for entire affine motions on their overlap with
   the disk union. Test necessity of fullness by paths in components, and
   seek an explicit fivefold exit. For arbitrary holomorphic functions,
   compare analytic lifts along a path and its affine image. Look for
   obstructions to matching a prescribed final germ even at a reachable
   point.
   Reformulate analytic continuation as algebraic continuation using
   scalar residue charts and comparisons of jets. Determine when finite
   readings suffice for a prescribed class of functions or returns.
   Bound the lengths of the words changing coordinates between patches.
2. Compare loop actions on whole germs, including multivalued inverse
   branches. Identify the hypotheses under which analytic holonomy
   (the change of branch around a loop) comes from algebraic transport.
   Investigate descent through a cyclic quotient and separate equality of
   values from equality of germs.
3. Extend the [tensor test](../continuation-tensors.md) to phases, derive
   the finite sample cut formula and check the fivefold perimeter tests.
   Pursue self-contained Lean proofs of the external spectral weight,
   the two-error bound and Gaussian cut theorems, including the full sum
   rule. Identify every dependence on an external result and every gap.
4. State compact Lean targets before proving them. Check examples and
   boundary cases, test the integrated result locally, replay the proofs
   in the kernel and obtain independent review of the actual artifacts.
   Distinguish formal proofs, written arguments and open questions.

Work stays on the local branch `codex/holonomy`. Use the
[project role guide](research-agents.md#portable-goal) for assignments,
model selection and concurrency limits.

## Mathematical status

1. [Path continuation](../proofs/holonomy-bridge.md) gives an isomorphism
   between the two algebras of liftable germs. For the motions themselves,
   strict continuation along every eligible path is equivalent to fullness.
   The fivefold contact supplies a counterexample at the upper endpoint.
   [Polynomial approximation](../proofs/holonomy-polynomial.md) characterizes
   every lift with infinitely many precision conditions. [Scalar residues
   and jets](../proofs/holonomy-residue.md) characterize the same graph using
   finitely many algebraic charts, including for nonpolynomial functions.
   [Residue review](../proofs/referee-report-holonomy-residue.md).
   The [word atlas](../proofs/holonomy-word-atlas.md) uses one closed-disk
   algebra for all paths and two fixed tenfold turns to change coordinates.
   One integer scales the path before the endpoint germs are chosen.
   Each lift admits all sufficiently small common patch radii.
   A loop of frames acts trivially on the plane even when the germ changes.
   Effective finite tests and bounds on word length remain open.
   [Word atlas review](../proofs/referee-report-atlas-oblique.md)
2. [Holonomy](../holonomy.md) gives the exact least exponent for finite
   affine returns, realizes every branch of a cyclic inverse by output
   rotation and treats observables on that disk.
   On the common domain of a loop family containing the constant loop
   and closed under reversal and concatenation, [finite orbits](../proofs/holonomy-finite.md)
   correspond exactly to integral dependence over the fixed germs.
   Each such finite orbit admits a separating jet depth. Determining a
   depth from a supplied relation with repeated factors remains open here.
   Gluing two inverse charts with their full domains remains a
   separate problem.
3. The [tensor proofs](../continuation-tensors.md) cover shared labels,
   phases, abelian code ranks, planar Gaussian integration and the
   fivefold perimeter formulas. The two-error rank estimate gives
   a wire bound for two sites and for a common upper profile at many
   sites. A fixed cut gives a spectral point. The unrestricted planar
   spectral construction, its identification with the code integral
   and the many-site bound with independent wire products remain
   formalization targets.
4. The linked modules give precise statements for these results.
   Integration, kernel replay and independent review are separate
   checks on the completed library.
