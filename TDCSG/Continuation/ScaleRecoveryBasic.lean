/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.ReciprocalGrid

/-!
# Three moments of a raw exit law

After clearing the denominators at `p, 2p, 3p`, the readings give the first
three power moments of the hyperbolic coordinate. This formulation keeps
the competing width separate from the width used for the target readings.
-/

@[expose] public section

open Real MeasureTheory

namespace TDCSG.Continuation.ScaleRecovery

open ReciprocalGrid

noncomputable section

/-- The denominator of the raw reading at the sampling step. -/
def denominator (L p : ℝ) : ℝ := cosh (L * p)

/-- The expected power of the hyperbolic sampling coordinate. -/
def moment (μ : Measure ℝ) (L p : ℝ) (j : ℕ) : ℝ :=
  ∫ t, coord L p t ^ j ∂μ

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem denominator_one_le (L p : ℝ) : 1 ≤ denominator L p := one_le_cosh _

theorem denominator_strictMonoOn {p : ℝ} (hp : 0 < p) :
    StrictMonoOn (fun L ↦ denominator L p) (Set.Ici 0) := by
  intro L hL W hW hLW
  exact cosh_strictMonoOn (mul_nonneg hL hp.le) (mul_nonneg hW hp.le)
    (mul_lt_mul_of_pos_right hLW hp)

theorem coord_integrable (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  have hi := hf.continuousOn.integrableOn_compact (μ := μ) (isCompact_Icc (a := 0) (b := 1))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at hi

theorem two_mul_cosh (x : ℝ) : cosh (2 * x) = 2 * cosh x ^ 2 - 1 := by
  rw [cosh_two_mul]
  linarith [cosh_sq_sub_sinh_sq x]

theorem three_mul_cosh (x : ℝ) : cosh (3 * x) = 4 * cosh x ^ 3 - 3 * cosh x := by
  rw [show 3 * x = 2 * x + x by ring, cosh_add, two_mul_cosh, sinh_two_mul]
  linear_combination -2 * cosh x * cosh_sq_sub_sinh_sq x

/-- The first three power moments in terms of the three raw readings. -/
theorem moments (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1) (L p : ℝ) :
    let c := denominator L p
    moment μ L p 1 = c * raw μ L p ∧
    moment μ L p 2 = (c ^ 2 - 1 / 2) * raw μ L (2 * p) + 1 / 2 ∧
    moment μ L p 3 = (c ^ 3 - 3 * c / 4) * raw μ L (3 * p) +
      3 * moment μ L p 1 / 4 := by
  let c := denominator L p
  have hi (j : ℕ) : Integrable (fun t ↦ coord L p t ^ j) μ := by
    apply coord_integrable hμ
    unfold coord
    fun_prop
  have clear (k : ℝ) : raw μ L (k * p) * cosh (k * (L * p)) =
      ∫ t, cosh (k * ((1 - 2 * t) * L * p)) ∂μ := by
    unfold raw FiniteClock.profile
    rw [integral_div]
    simp only [mul_left_comm L k]
    rw [div_mul_cancel₀ _ (cosh_pos _).ne']
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t ↦ congrArg cosh (by ring)
  refine ⟨?_, ?_, ?_⟩
  · simpa [c, denominator, moment, coord, mul_comm] using (clear 1).symm
  · have he := clear 2
    simp_rw [two_mul_cosh] at he
    change _ = (∫ t, 2 * coord L p t ^ 2 - 1 ∂μ) at he
    rw [integral_sub ((hi 2).const_mul 2) (integrable_const _), integral_const_mul] at he
    simp only [integral_const, probReal_univ, one_smul] at he
    change raw μ L (2 * p) * (2 * c ^ 2 - 1) = 2 * moment μ L p 2 - 1 at he
    linear_combination -he / 2
  · have he := clear 3
    simp_rw [three_mul_cosh] at he
    change _ = (∫ t, 4 * coord L p t ^ 3 - 3 * coord L p t ∂μ) at he
    have h₁ : Integrable (fun t ↦ 3 * coord L p t) μ := by
      simpa using (hi 1).const_mul 3
    rw [integral_sub ((hi 3).const_mul 4) h₁, integral_const_mul, integral_const_mul] at he
    simp only [moment, pow_one, denominator]
    linear_combination -he / 4

/-- Centered square and its product with the coordinate, expressed in power moments. -/
theorem centered (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1) (L p a : ℝ) :
    (∫ t, (coord L p t - a) ^ 2 ∂μ) =
      moment μ L p 2 - 2 * a * moment μ L p 1 + a ^ 2 ∧
    (∫ t, coord L p t * (coord L p t - a) ^ 2 ∂μ) =
      moment μ L p 3 - 2 * a * moment μ L p 2 + a ^ 2 * moment μ L p 1 := by
  have hi (j : ℕ) : Integrable (fun t ↦ coord L p t ^ j) μ := by
    apply coord_integrable hμ
    unfold coord
    fun_prop
  have h₁ : Integrable (coord L p) μ := by simpa using hi 1
  constructor
  · calc
      (∫ t, (coord L p t - a) ^ 2 ∂μ) =
          ∫ t, coord L p t ^ 2 - (2 * a) * coord L p t + a ^ 2 ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by ring)
      _ = _ := by
        have hsub : Integrable (fun t ↦ coord L p t ^ 2 - (2 * a) * coord L p t) μ :=
          (hi 2).sub (h₁.const_mul (2 * a))
        rw [integral_add hsub (integrable_const (a ^ 2)),
          integral_sub (hi 2) (h₁.const_mul (2 * a)), integral_const_mul]
        simp [moment]
  · calc
      (∫ t, coord L p t * (coord L p t - a) ^ 2 ∂μ) =
          ∫ t, coord L p t ^ 3 - (2 * a) * coord L p t ^ 2 + a ^ 2 * coord L p t ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by ring)
      _ = _ := by
        have hsub : Integrable (fun t ↦ coord L p t ^ 3 - (2 * a) * coord L p t ^ 2) μ :=
          (hi 3).sub ((hi 2).const_mul (2 * a))
        rw [integral_add hsub (h₁.const_mul (a ^ 2)),
          integral_sub (hi 3) ((hi 2).const_mul (2 * a)), integral_const_mul, integral_const_mul]
        simp [moment]

end

end TDCSG.Continuation.ScaleRecovery
