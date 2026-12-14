/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# The crossover integral for nearly equal exponential rates

The primitive of the weight `h * (1 - h)` at odds `w = h / (1 - h)`
has a Gaussian majorant after setting `w = exp (β * (d - r ^ 2))`.
-/

@[expose] public section

open Real Set MeasureTheory

namespace TDCSG.Smoothing.TwistCrossover

/-- Integral of the fraction weight up to the fraction with odds `w`. -/
noncomputable def mass (w : ℝ) : ℝ := w ^ 2 * (3 + w) / (6 * (1 + w) ^ 3)

theorem mass_eq {w : ℝ} (hw : 0 ≤ w) :
    mass w = (w / (1 + w)) ^ 2 / 2 - (w / (1 + w)) ^ 3 / 3 := by
  unfold mass
  field_simp
  ring

/-- Finite bounds for a range of positive odds, with asymptotically equal sides
when the upper endpoint tends to zero. -/
theorem mass_bounds {w W : ℝ} (hw : 0 ≤ w) (hW : w ≤ W) :
    w ^ 2 / 2 / (1 + W) ^ 3 ≤ mass w ∧ mass w ≤ w ^ 2 / 2 := by
  unfold mass
  constructor
  · calc
      _ ≤ w ^ 2 / 2 / (1 + w) ^ 3 := by gcongr
      _ ≤ _ := by
        field_simp
        nlinarith [pow_nonneg hw 3]
  · field_simp
    nlinarith [pow_nonneg hw 3, pow_nonneg hw 4, pow_nonneg hw 5]

/-- The integral which describes the transition through tangency. -/
noncomputable def kernel (β d : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), mass (exp (β * (d - r ^ 2)))

/-- Gaussian estimate at large negative separation. -/
noncomputable def leading (β d : ℝ) : ℝ :=
  exp (2 * β * d) * √(π / (2 * β)) / 4

/-- Quantitative relative bounds, valid for every separation, including the
region where direct numerical evaluation of the fast fraction loses precision. -/
theorem kernel_bounds {β : ℝ} (hβ : 0 < β) (d : ℝ) :
    leading β d / (1 + exp (β * d)) ^ 3 ≤ kernel β d ∧ kernel β d ≤ leading β d := by
  let g := fun r : ℝ ↦ exp (2 * β * d) / 2 * exp (-(2 * β) * r ^ 2)
  let f := fun r : ℝ ↦ mass (exp (β * (d - r ^ 2)))
  let c := (1 + exp (β * d)) ^ 3
  have h (r : ℝ) : g r / c ≤ f r ∧ f r ≤ g r := by
    have he : g r = exp (β * (d - r ^ 2)) ^ 2 / 2 := by
      dsimp [g]
      rw [div_mul_eq_mul_div, ← exp_add, sq (exp _), ← exp_add]
      ring_nf
    rw [he]
    apply mass_bounds (exp_pos _).le
    exact exp_le_exp.mpr (by nlinarith [mul_nonneg hβ.le (sq_nonneg r)])
  have hg : IntegrableOn g (Ioi (0 : ℝ)) :=
    ((integrable_exp_neg_mul_sq (show 0 < 2 * β by positivity)).const_mul _).integrableOn
  have hf : IntegrableOn f (Ioi (0 : ℝ)) := by
    have hc : Continuous f := by
      unfold f mass
      fun_prop (disch := intros; positivity)
    apply hg.mono' hc.aestronglyMeasurable
    filter_upwards with r
    have hn : 0 ≤ f r := by unfold f mass; positivity
    rw [Real.norm_of_nonneg hn]
    exact (h r).2
  have hi : (∫ r in Ioi (0 : ℝ), g r) = leading β d := by
    unfold g leading
    rw [integral_const_mul, integral_gaussian_Ioi]
    ring
  unfold kernel
  rw [← hi, ← integral_div]
  exact ⟨integral_mono (hg.div_const c) hf (fun r ↦ (h r).1),
    integral_mono hf hg (fun r ↦ (h r).2)⟩

theorem kernel_pos {β : ℝ} (hβ : 0 < β) (d : ℝ) : 0 < kernel β d := by
  apply lt_of_lt_of_le _ (kernel_bounds hβ d).1
  unfold leading
  positivity

open Filter
open scoped Topology

/-- Gaussian equivalence for a moving rate and a moving separation. -/
theorem tendsto_kernel_div_leading {ι : Type*} {l : Filter ι} {β d : ι → ℝ}
    (hβ : ∀ᶠ i in l, 0 < β i) (hd : Tendsto (fun i ↦ β i * d i) l atBot) :
    Tendsto (fun i ↦ kernel (β i) (d i) / leading (β i) (d i)) l (𝓝 1) := by
  have he : Tendsto (fun i ↦ exp (β i * d i)) l (𝓝 0) := tendsto_exp_atBot.comp hd
  have hc : Tendsto (fun i ↦ 1 / (1 + exp (β i * d i)) ^ 3) l (𝓝 1) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (1 : ℝ))).div
      ((he.const_add 1).pow 3) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hc tendsto_const_nhds ?_ ?_
  · filter_upwards [hβ] with i hi
    have hp : 0 < leading (β i) (d i) := by unfold leading; positivity
    rw [le_div_iff₀ hp, one_div, inv_mul_eq_div]
    exact (kernel_bounds hi (d i)).1
  · filter_upwards [hβ] with i hi
    have hp : 0 < leading (β i) (d i) := by unfold leading; positivity
    exact (div_le_one hp).mpr (kernel_bounds hi (d i)).2

end TDCSG.Smoothing.TwistCrossover
