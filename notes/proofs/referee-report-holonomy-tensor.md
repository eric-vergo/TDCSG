# Independent referee report on continuation tensors

Authors Eric Vergo and OpenAI GPT-6.3 Astra

**Verdict.** I reviewed the tensor proofs independently of their authors.
I found no blocking defect in the results described in the
[tensor account](../continuation-tensors.md) and [holonomy §7](../holonomy.md).
The single-cut stability theorem has a self-contained Lean proof relative
to Mathlib. The full planar spectral theorem and its unrestricted
approximation corollary remain open in this formalization.

## Comparison with Arithmetic tensor geometry

1. **Two simultaneous errors.** The [paper's rank bound](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L424-L482)
   agrees with [`robust_shared`](../../TDCSG/Tensor/SharedEnergy.lean),
   including the logarithm base, grid exponents and full range of relative
   errors. Each occurrence carries one index. Taking preimages of site cuts
   keeps all occurrences at a site together. The real coordinates suffice
   because both grids are real and the target has entries zero or one.
   [`Blocks.rank` and `Blocks.energy_eq`](../../TDCSG/Tensor/SharedBlocks.lean)
   derive the rank and all the energy from the support. In particular the
   hypotheses of `robust_cut` are discharged for the actual target.
   Averaging selects an identity block. Bessel's inequality bounds the
   kernel dimension. Both determinant estimates apply to the same nonzero
   minor, with independently chosen row and column embeddings. The
   [grid argument](../../TDCSG/Tensor/MinorGrid.lean) uses independence
   only for surviving terms. It places no rank or norm bound on the
   divisible error. The [comparison](../../TDCSG/Tensor/RobustIdentity.lean)
   handles a nonpositive retained fraction separately.

2. **Weights and restrictions.** The [planar theorem](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L219-L252)
   involves compatible spectral functionals and their supremum.
   [`cutValue_shared`](../../TDCSG/Tensor/Cut.lean) derives the shared
   weight by integrating actual ranks. [`cutPoint`](../../TDCSG/Tensor/Spectral.lean)
   realizes the spectral laws for a fixed nontrivial cut. The two-site
   calibration works at positive distance. Coincident sites alone would
   give a vacuous scale equation. The [sum inequality](../../TDCSG/Tensor/SpectralSum.lean)
   is conditional on a spectral point. The [three-site example](../../TDCSG/Tensor/SpectralFailure.lean)
   rules out substituting the normalized exponential of the integrated
   log rank. At positions $0,1,2$ two padded binary wires each have cut
   value one. Their sum has value $2\\log_2 3>1+2$.
   Neither compatible calibration on the plane nor the paper's two-error
   estimate for the spectral supremum follows from these results.

3. **Powers.** [Corollary 1.2](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L261-L270)
   asks for a lower bound on the supremum per copy and, for wire sums,
   a large actual summand. [`two_site_wire_bound`](../../TDCSG/Tensor/RobustLimit.lean)
   proves the second assertion for two sites, with the target power
   specified by its block shape. Its conclusion includes a positive
   alphabet size. [`common_profile_bound`](../../TDCSG/Tensor/SharedLimit.lean)
   uses genuine tensor powers and allows a different dominating wire
   product at each exponent. [`Covered`](../../TDCSG/Tensor/SharedSum.lean)
   bounds every summand on every site cut by the same product.
   Local linear restrictions of that product imply this hypothesis.
   This is a substantive extra condition when costs are to be charged
   to an actual summand. A maximum on each cut can come from a different
   summand. The unrestricted conclusion and the spectral limit inferior
   still require proof.

4. **Codes.** The [code formula](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6481-L6525)
   has two distinct identifications. The [quotient calculation](../../TDCSG/Tensor/Code.lean)
   proves the projection count for the complex coset tensor.
   [Gaussian integration](../../TDCSG/Tensor/GaussianCode.lean) gives its
   planar cut value, with the standard normal density and factor
   $\\sqrt{2\\pi}/2$. Integrability is proved even at zero angular
   average. The equality with every ordinary spectral system in arbitrary
   dimension remains external.

## What the disk tests establish

The [binary tensor](../../TDCSG/Tensor/Orbit.lean) starts from compatibility
of assignments under ambient reachability. Quotienting follows from that
test. [Taylor transport](../../TDCSG/Tensor/PhaseTaylor.lean) fixes both
binary monomials. For closed and hull arrows the representing motion
may use a larger radius. The inverse slope gives $a_j+k=a_i$ for phase
labels. A selected primitive loop forces an inconsistent equation.
The five labels are formal basis elements. Their analytic representatives
span a line. Lean's real logarithm at zero gives no spectral interpretation
of the inconsistent tensor.

For distinct sites [pair positivity](../../TDCSG/Tensor/OrbitDisk.lean)
recovers the strict threshold and tests closed attainment there. It
forgets the prescribed slope. The exit chord is approximately $3.12262$.
The [sample identity](../../TDCSG/Tensor/OrbitWeight.lean) connects
the geometric supremum to tensor measurements. Width monotonicity for
the finite necklace and finite nets for the dense orbits give the
[three weights](../../TDCSG/Tensor/Hexagon.lean), approximately
$5.67010$, $10.34489$ and $10.34489$. The empty sample contributes zero.
The general interpretation of integrated width as half a polygon's
perimeter is explained in prose. The special values use direct width
calculations in Lean.

## Independent checks

I ran a fresh Lean client against the compiled `TDCSG.Tensor` and
`TDCSG.Tensor.SpectralFailure` modules. It checked a unit binary wire
under Gaussian integration, rank five across a split common label,
calibration at $0,1$, the binary line counterexample, the hull supremum
expressed with `sampleValue`, and a singleton corner carrying all loops.
It also constructed a two-site identity approximation and wire sum.
For the two-by-two identity it verified the rank estimate with
$Z=-3I/2$, $G=2I$, $E=I/2$, $b=q=1$, $\\epsilon=1/2$ and separately
proved positivity of the retained fraction. The axiom inspection of
147 distinct tensor theorems returned only subsets of `propext`,
`choice` and `Quot.sound`. These were client checks against compiled
modules. I did not run a separate clean build or verify the paper's
external spectral proofs.
