# Referee report on spatial propagation and phase compression

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [fivefold compact-operator obstruction](walls-spin-propagation.md)
and [same-state modulus-twelve zero](physics-phase-compression.md)
pass independent review. They concern different registers. The first
uses the full area space with pointwise detectors. The second uses
counting measure on twelve residues and a specified input vector.
No realization of that input by a disk word is assumed or proved.

## Spatial operators

1. [The algebra](../../TDCSG/Walls/SpinPropagation.lean) takes the norm
   closure of sums and products of actual disk pullbacks and bounded
   operators represented pointwise. Membership of the pullbacks follows
   from a literal signed word for every group element. An inverse turn
   has the same uniform wave bound by evaluation at the inverse image.
   Pullback uses $f(gx)$, so its adjoint uses $g^{-1}$.
   [Detector fields](../../TDCSG/Walls/SpinPropagationDetector.lean)
   supply operators and their adjoints under almost everywhere strong
   measurability and an essential bound. In finite dimension the converse
   uses the constant basis sections on the finite-area union. Testing
   the resulting columns on indicators times rational complex vectors
   gives one conull set on which the matrix norm is bounded. Thus the
   algebra covers position-dependent spin gates. It uses no assumption
   of compactness on the detector multipliers.
2. The [weighted waves](../../TDCSG/Walls/SpinPropagationWaves.lean)
   test against inner products of two square-integrable sections.
   Pairwise frequency differences give only the five diagonal limits,
   hence a norm scale of $\sqrt5$ for the unnormalized wave. Weak
   convergence and compactness give norm convergence of the compact
   error to zero. The [transfer argument](../../TDCSG/Walls/SpinPropagationTransfer.lean)
   cancels the strictly positive scale. Taking the negative of a compact
   algebra element as perturbation forces it to vanish. The triangle
   inequality gives the projector lower bound and $I/2$ attains it.
   For a contraction fixing the range, $(Q-T)x=-T(I-Q)x$ gives the
   upper bound one and the compact perturbation inequality gives the
   reverse. A downstream test constructs a nonzero line for every
   positive radius, avoiding the null-area degeneracy.
3. In the written finite-group argument simultaneous approximation
   concerns finitely many direction and translation pairs. A bounded
   recurring difference gives a genuine period, whose multiples tend
   to infinity. Otherwise the approximating integers tend to infinity.
   Distinct directions ensure decay of every off-diagonal term.
   The conclusion extends to Cartesian powers by integrating out all
   but the first coordinate. The norm bound is an isometry into the
   quotient by compacts. Spectral permanence applies to the closed
   unital star algebra in both ambient algebras, so even nonnormal
   operators keep their spectrum. The comparison with
   [de Laat, Vigolo and Winkel, Theorem A, Corollaries B and C and Remark 1.3](https://arxiv.org/pdf/2308.07006)
   uses surjectivity in the nonfree case. Their irreducibility and
   strong ergodicity criteria are separate from the direct wave proof.

## Propagation depth

The sharp rates are **written proofs**. The word defect and the resulting
support separation are Lean results.

- For the lower bound, no pair of fifth roots sums to zero. The real
  wave thus has second moment tending to $5/2$ under probability area.
  Its uniform bound of five and vanishing mean force positive and
  negative parts with means bounded away from zero. The bounded ratio
  of successive large Fibonacci frequencies lets one make the total
  defect smaller than a fixed contrast at Lipschitz cost $O(L)$. A
  negative patch of fixed positive area gives the same order lower
  bound even in $L^1$. Below the necklace threshold,
  [common signatures](../../TDCSG/Walls/SpinSites.lean) and
  [finite center orbit](../../TDCSG/Walls/SyndromeBall.lean) let one
  shrink the ball until all images together miss an open patch. Inverse
  words exclude every transfer of a tent on that patch back into the ball.
- For the upper bound the [finite routes](../../TDCSG/Walls/Scan.lean)
  are closed-disk words even at equality. Only the local
  [translations](physics-single-seed.md) require strict slack, available
  because the first infinite orbit precedes the necklace threshold.
  The four translations use a fixed finite menu. An intermediate
  coordinate node needs no sheet. The first-choice branch partition
  retains coincident image points on different sheets.
- The return gaps are comparable to $N$ by quadratic irrationality
  and Fibonacci convergents. The reduced rational grid has uniformly
  bounded multiplicity since $c d/n<1/(Nd)$ and $n=O(N)$ imply
  $d^2=O(1)$. This gives uniform quadrature error $O(1/N)$ even at
  sheet boundaries, using the area of a thin neighborhood of finitely
  many curves. The constant-function denominator tends uniformly to a
  positive limit. Restricted measure-preserving words and symmetric
  ordered pairs give self-adjointness. Class averaging fixes constants
  and is idempotent. The resulting projections converge strongly but
  remain at distance one from the projection onto constants. The
  quadratic word count lower bound applies to representations of this
  particular class average. A universal minimum word count at the same
  depth and error remains to be tested.

## Same-state arithmetic

1. I recomputed the state from additive order. In residue order starting
   at zero this gives $(0,1,1,0,-1,1,-1,1,-1,0,1,1)$. Summing
   $\overline{v_{nj}}v_j$ gives
   $(0,9,4,-1,-4,9,-4,9,-4,-1,4,9)$. The sum is 30, so the mean after
   normalization is $30/(12\cdot9)=5/18$. Successive subtraction of
   proper-divisor contributions gives $(9,-5,-10,-8,2,12)$.
   The [finite proof](../../TDCSG/Physics/PhaseCompressionBasic.lean)
   includes singular powers and multiples of twelve. The unit table has
   rank one. The minor on residues $0,4,6,10$ has determinant $-1$,
   and there are only two distinct column types in the local array,
   so the physical split has rank two.
2. The [analytic factorization](../../TDCSG/Physics/PhaseCompression.lean)
   uses the entire cleared identity and cancels $s-1$ off one.
   The [binary chart](../../TDCSG/Physics/PhaseCompressionZeta.lean)
   has a telescoping correction of one before multiplication by the
   primitive mean. Its remaining paired series has positive first term
   and nonnegative terms. The binary factor is nonzero for $0<x<1$.
   Thus the strict endpoint signs give a real zero of the readout
   where zeta is nonzero. The nonzero mean excludes any continuation
   path visiting one. The examples check the sum, the path criterion
   and the zero also for Mathlib's congruence L-function.
3. In the written proof $D'$ is positive for $\sigma\ge1/2$ since
   $r<3/4$ and $t<2/3$. The coefficient $(-144+240t^2)r^2$ of
   $\cos(2\theta)$ is negative. Together with the two endpoint tests
   this forces both prime phases to equal one at any zero as far
   right as the real zero $\beta$. Irrational frequency ratio forces
   height zero. For each fixed tolerance, compactness gives a bound on
   gaps between phase returns. Disjoint translated disks of radius less
   than $\pi/\log 2$ then give linearly many distinct simple polynomial
   zeros immediately to the left by Rouché's theorem. Coincidences with
   zeta could increase the multiplicity in the continued readout.

## Scope of the angle tests

These numerical-range arguments are **written proofs**.

- On a single unit-character space the full matrix is the scalar
  character series times an invertible holomorphic matrix for
  $\Re s>0$, interpreted meromorphically at a pole. Powers of each
  local matrix range over a finite set. A zero of a quadratic form
  therefore need not change a local invariant factor. Below twelve
  only six and ten require two distinct primes. For each local trivial
  block the two rotated Hermitian determinants reduce to
  $(d^2+1-pr^2)/(4d)>0$. The sector bound is centered after rotation.
  A nontrivial local character gives the identity inverse factor.
  Tensor congruences add the two strict angular bounds. Inversion
  reverses angles by setting $v=Aw$ in $v^*A^{-1}v$. This checks
  minimality in a single character space, including complex parameters.
- At the universal prime-sum boundary, at least one prime outside the
  modulus contributes a strictly smaller scalar angle. The orthogonal
  sum over character blocks retains strict positivity. Conversely
  geometric strings leave only two endpoint errors. Their resolvents
  are uniformly bounded at each selected prime, so a finite tensor can
  achieve strictly negative real part at any prescribed real argument
  between one and the boundary. At least one real component then has
  negative quadratic form. Interpolation with the zero-residue vector
  stays away from the origin. The squarefree real test includes
  equality for a fixed finite sum. A finite modulus cannot reach the
  infinite-sum endpoint.
- The [fixed-modulus calculations](physics-phase-compression.md#exact-tests-at-fixed-modulus)
  extend the written squarefree result. On a prime-power order chain
  diagonal unitary conjugation removes all edge phases because there
  are no cycles. At complex parameters the centered squarefree local
  determinant vanishes at both bounding rays with positive diagonal.
  Two opposite tensor form values combine using squared moduli in
  congruence coordinates. These extensions concern the unit-invariant
  block. For mixed characters a next test is to optimize the sector
  centers as well as widths, including Euler factors at omitted primes.

## Public verification

With `GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake`
as command prefix, `build TDCSG` completed 10,150 jobs and
`build TDCSG.Physics.PhaseCompression` completed 8,165. Each reported
the same 20 pre-existing unused-tactic warnings in the eightfold and
twelvefold critical-radius files. The `test` driver passed 4,654 engine
checks and 16 PILean animations with no errors or label gaps under
three pixels. No proof placeholders, new axioms or `native_decide`
occur in the seven sources.

All seven files also passed individual checks with
`env lean -DmaxSynthPendingDepth=3 -DautoImplicit=false -DrelaxedAutoImplicit=false`,
using the [project options](../../lakefile.toml). A bare standalone
`env lean` on `SpinPropagation.lean` failed instance synthesis and hit
the heartbeat limit. The configured build and both downstream files
below pass without raising the heartbeat limit.

| Module | Theorems | Definitions |
| --- | ---: | ---: |
| SpinPropagation | 16 | 5 |
| SpinPropagationDetector | 6 | 1 |
| SpinPropagationTransfer | 7 | 1 |
| SpinPropagationWaves | 4 | 0 |
| PhaseCompressionBasic | 21 | 12 |
| PhaseCompression | 17 | 2 |
| PhaseCompressionZeta | 1 | 0 |

The main import includes 73 roots and excludes `PeriodicSeriesComparison`.
The separate analytic import includes the comparison and 53 roots,
sharing 33 with the main import. All 93 distinct public declarations
passed `#check` and `#print axioms`, including two generated match helpers
which warn about unstable names. Both exports contained every selected
root with the expected kind. The printed and exported axioms in each
case were exactly `propext`, `Classical.choice` and `Quot.sound`.
Lean 4.36.0 accepted both exports separately from an empty default kernel.

| Import | Bytes | Theorems | Definitions | Inductives | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| TDCSG | 260,084,850 | 32,146 | 8,959 | 919 | 1,006 | 921 |
| TDCSG.Physics.PhaseCompression | 394,422,998 | 44,042 | 10,717 | 1,008 | 1,100 | 1,010 |

## Reproducing the checks

Use the [wall replay procedure](referee-report-walls-orbit.md#reproducing-the-replay)
with the [kind extension](referee-report-walls-star.md#reproducing-the-replay).
Run once per import in the table, using that module both in the
inventory and axiom files and as the module argument to `leanexport`.
Include `#check` for every name. Use the same selector in both runs.

```lean
  let selected (m : Name) := [
    `TDCSG.Walls.SpinPropagation, `TDCSG.Walls.SpinPropagationDetector,
    `TDCSG.Walls.SpinPropagationTransfer, `TDCSG.Walls.SpinPropagationWaves,
    `TDCSG.Physics.PhaseCompressionBasic, `TDCSG.Physics.PhaseCompression,
    `TDCSG.Physics.PhaseCompressionZeta].contains m
```

Save each set of examples in a separate Lean file and run
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean`
with its path.

<details>
<summary>Main import</summary>

```lean
import TDCSG

open TDCSG TDCSG.Five TDCSG.Supercritical MeasureTheory
open TDCSG.Physics.PhaseCompression TDCSG.Physics.PhaseSector
open scoped Real goldenRatio

noncomputable section

local notation "SpinPair" => EuclideanSpace ℂ (Fin 2)

example (r C : ℝ) (A : ℂ → SpinPair →L[ℂ] SpinPair)
    (hm : AEStronglyMeasurable A (volume.restrict (closedUnion r)))
    (hb : ∀ᵐ z ∂volume.restrict (closedUnion r), ‖A z‖ ≤ C)
    (K : SpatialL2 r SpinPair →L[ℂ] SpatialL2 r SpinPair) (hk : IsCompactOperator K) :
    let U := diskPullback (E := SpinPair) r (FiniteErrors.wordPerm 5 r [.a, .bInv])
    let T := U.adjoint * (detectorMultiplier hm hb).adjoint * U
    ‖T‖ ≤ ‖T + K‖ := by
  apply norm_le_norm_add_compact_of_mem_spatialAlgebra _ hk
  exact (spatialAlgebra r).mul_mem ((spatialAlgebra r).mul_mem
    (adjoint_diskPullback_mem_spatialAlgebra _)
    (adjoint_detectorMultiplier_mem_spatialAlgebra hm hb)) (diskPullback_mem_spatialAlgebra _)

example (r : ℝ) (hr : 0 < r) :
    ∃ W : Submodule ℂ (SpatialL2 r ℂ), ∃ _ : FiniteDimensional ℂ W, W ≠ ⊥ ∧
      Metric.infDist W.starProjection (spatialAlgebra (E := ℂ) r) = 1 / 2 ∧
      ‖W.starProjection - 1‖ = 1 := by
  let μ := volume.restrict (closedUnion r)
  have hu : μ Set.univ = volume (closedUnion r) := Measure.restrict_apply_univ _
  let : NeZero μ := ⟨fun he ↦ (volume_closedUnion_pos hr).ne' (by rw [← hu, he]; simp)⟩
  let : IsFiniteMeasure μ := ⟨hu.trans_lt (volume_closedUnion_ne_top r).lt_top⟩
  let f := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1 : ℂ)
  have hf : f ≠ 0 := by
    intro h
    obtain ⟨x, hx, hx'⟩ := (indicatorConstLp_coeFn (p := 2) (c := (1 : ℂ))
      (hs := MeasurableSet.univ) (hμs := measure_ne_top μ _)
      |>.and (h.symm ▸ Lp.coeFn_zero ℂ 2 μ : ∀ᵐ x ∂μ, f x = 0)).exists
    have hh : f x = 1 := hx.trans (by simp)
    exact one_ne_zero (hh.symm.trans hx')
  let W := Submodule.span ℂ {f}
  let : FiniteDimensional ℂ W := FiniteDimensional.span_singleton ℂ f
  have hW : W ≠ ⊥ := by
    intro he
    exact hf (show f ∈ (⊥ : Submodule ℂ (SpatialL2 r ℂ)) from
      he ▸ (Submodule.subset_span (Set.mem_singleton f) : f ∈ W))
  exact ⟨W, inferInstance, hW, infDist_starProjection_spatialAlgebra W hW,
    norm_starProjection_sub_eq_one_of_mem_spatialAlgebra W hW
      (spatialAlgebra r).one_mem (ContinuousLinearMap.norm_id_le) (fun _ _ ↦ rfl)⟩

example (n : ℕ) (r : ℝ) (z : ℂ) (hz : 0 ≤ (goldenMode n z).re) :
    -(2 * (20 * π * |ψ| ^ n)) ≤
      (goldenMode n (applyWord 5 r [.aInv, .b] z)).re :=
  applyWord_not_mem_negative_goldenMode (by simp) hz

example : power (2 : ZMod 12) * power 6 = power 0 := by
  rw [power_mul, show (2 : ZMod 12) * 6 = 0 by decide]

example : readout state 0 = 0 ∧ readout state 3 = -1 / 9 ∧
    readout state 4 = -4 / 9 ∧ readout state 5 = 1 := by
  norm_num [readout_table, show value 0 = 0 by decide, show value 3 = -1 by decide,
    show value 4 = -4 by decide, show value 5 = 9 by decide]

example : (phase (readout state)).rank = 1 ∧
    ¬ ∃ (a : ZMod 4 → ℂ) (b : ZMod 3 → ℂ),
      ∀ j : ZMod 12, state j = a (j.val : ZMod 4) * b (j.val : ZMod 3) :=
  ⟨readout_rank_one, state_not_product⟩
```

</details>

<details>
<summary>Separate analytic import</summary>

```lean
import TDCSG.Physics.PhaseCompression

open Filter Topology TDCSG.Continuation TDCSG.Continuation.PeriodicSeries
open TDCSG.Physics.PhaseCompression

noncomputable section

private def a (n : ℕ) : ℂ := readout state n

private theorem pa : Function.Periodic a 12 := by
  intro n
  simp only [a, Nat.cast_add, ZMod.natCast_self, add_zero]

example (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ a (n + 1) / ((n : ℂ) + 1) ^ s)
      (polynomial s * riemannZeta s) := by
  rw [← continued_eq (by rintro rfl; simp at hs)]
  exact hasSum_extension (by decide) pa hs

example {x y : ℂ} (hx : 1 < x.re) (γ : Path x y) :
    (series 0 a : Germ (𝓝 x) ℂ) ∈ AnalyticPath.domain γ ↔ ∀ t, γ t ≠ 1 := by
  rw [PeriodicSeries.mem_domain_iff (by decide) pa hx, show mean 12 a = 5 / 18 from readout_mean]
  norm_num

example : ∃ x : ℝ, 1 / 2 < x ∧ x < 1 ∧
    ZMod.LFunction (readout state) x = 0 ∧ riemannZeta x ≠ 0 := by
  obtain ⟨x, hl, hu, _, hz, hn⟩ := exists_extra_real_zero
  exact ⟨x, hl, hu, (extension_eq_LFunction (readout state)
    (Complex.ofReal_ne_one.mpr hu.ne)).symm.trans hz, hn⟩
```

</details>
