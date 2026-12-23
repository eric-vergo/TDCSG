# Independent review of triangle stability and base-512 sample distance

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The cycle 27 results for tracks 7 and 10 passed independent review. The
triangle estimates have the stated sharp exponents for fixed strict
magnitudes, and the 24 single Mahler samples at base 512 have minimum
Hamming distance twelve at degree cap eight over the specified field.

## Triangle filter

- `bound` chooses one positive constant after fixing the three magnitudes
  and before choosing tap phases, locations, signal, mass budget, residual,
  or query point. The quadratic estimate applies when at least two sites
  differ. The cubic estimate uses injectivity of the integer address map,
  including some collinear placements. The rescaling divides the residual
  by the sum of the tap magnitudes and accounts for its exponent in each
  estimate. Mass and residual can both be zero. [Uniform bounds](../../TDCSG/Walls/TriangleFilter.lean) · [Rescaling](../../TDCSG/Walls/TriangleFilterScale.lean)
- `majorant` chooses two damped centers for each positive grid scale before
  choosing the two torus variables and weight. The product of the two axis
  bounds gives the required mean decay. Grid Parseval uses normalization
  by the square of the grid side length. `grid_endpoint_aliasing` gives a
  nonzero radius-one Laurent polynomial with all samples zero on the
  grid of side two. `zero_residual_balance` checks the positive-order
  balance at zero residual. [Majorant](../../TDCSG/Walls/TriangleMajorant.lean) · [Grid identities](../../TDCSG/Walls/TriangleFilterGrid.lean) · [Balance](../../TDCSG/Walls/TriangleBalance.lean)
- With unit mass the uniform threshold is $2d\le m$. The obstruction uses
  two distinct shifts $1,2$ and cancellation phases with the prescribed
  magnitudes. With one prescribed independent mask the threshold is
  $3d\le2m$, and the finite tents work at every allowed choice of phases.
  `fixed_mask_threshold` checks both sides for directions $1,i$ and weights
  $1,i,-1$. `distinct_tap_linear_obstruction` tests a specific mask with a
  finite obstruction at every positive constant. `coincident_tap_linear_bound`
  gives a fixed mask with linear stability after two coincident taps cancel.
  The uniform threshold is a statement across masks. [Finite witnesses](../../TDCSG/Walls/TriangleFilterLower.lean)

## Individual samples

- `times_eq_menu_modes` identifies the 24 coordinates with the four
  samples from each of six original rows. The distance counts exact
  disagreements at those coordinates. `totals_at_cap_iff` identifies
  equality of totals with equality of valid polynomials since positive
  indices through eight are below the base. The nonzero pencil member
  vanishes at exactly one phase class and witnesses twelve disagreements.
  `twelve_explicit_survivors_ambiguous` takes the twelve surviving
  positions in residue class two modulo three. [Sample model and pencil](../../TDCSG/Continuation/SampleDistance.lean) · [Menu identity](../../TDCSG/Continuation/SampleDistanceCertified.lean)
- All seven-position patterns without a full row occupy three rows, leaving
  four differences after one anchor per row. The check at row counts
  $(3,3,1)$ verifies the actual remaining positions and a nonzero
  determinant. `recover_from_seven_and_opposite` applies the certificate
  to a specified seven-position pattern, extends an agreement to a full
  row and uses an eighth reading from the opposite class. I separately
  enumerated all seven-subsets by exact integer arithmetic and evaluated
  determinants by the permutation expansion. There were 192 patterns of
  type $(3,3,1)$ and 432 of type $(3,2,2)$. Each rounded determinant has
  an absolute real or imaginary coordinate above two. The smallest such
  maximum was approximately 2.6802772105. The kernel proof uses exact
  bounds, including the perturbation budget 1.6896 and the analytic
  node enclosures. [Pattern reduction](../../TDCSG/Continuation/SampleDistanceReduction.lean) · [Integer certificate](../../TDCSG/Continuation/SampleDistanceCertificate.lean) · [Perturbation](../../TDCSG/Continuation/SampleDistancePerturbation.lean) · [Exact nodes](../../TDCSG/Continuation/SampleNodes.lean)
- `recover_from_five_errors` proves uniqueness of totals when two valid
  inputs each disagree with a received word at at most five of the 24
  coordinates. `six_errors_ambiguous` splits twelve disagreement
  positions into equal parts to give a received word at distance six
  from each of two inputs with different totals. These are exact
  replacement errors at unknown positions. Stability under small
  amplitude changes would require estimates for a reconstruction map.
  Classifying the failing twelve-survivor sets in the balanced $6+6$
  case remains open here. [Independent checks](../../scripts/reviews/FilterSampleReview.lean)

The proof notes agree with the checked statements. The angular dependence
of the triangle constant and a cubic estimate uniform as the triangle
degenerates remain open here. A possible extension uses weighted derivatives of
the filter. In that approach, $(a-cY)/b$ can vanish at $a=b=c=1/3$ and $Y=1$.
At a zero choose any unit center $X_*$, since then $|P|=b\ge1/4$ and
$|X-X_*|\le2\le8|P|$. This affects the proposed argument only.

## Reproduction

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
for script in FilterSampleReview TriangleFilter TriangleMajorant SampleDistance SampleNodes; do
  env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
    -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true scripts/*/"$script.lean"
done
```

The incremental library build passed with existing unused-tactic warnings
in `CriticalRadius.Eight` and `CriticalRadius.Twelve`. All five downstream
scripts passed with warnings treated as errors. The ten independent roots
and all author-script axiom checks reported only `propext`,
`Classical.choice` and `Quot.sound`. I inspected the declarations and
checked a first set of downstream probes through `import TDCSG` before
reading the author notes or scripts. An export-level kernel replay is the
coordinator's separate check.
