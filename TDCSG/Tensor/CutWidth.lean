/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Planar mean width

The normalization gives a segment its Euclidean length.
-/

@[expose] public section

open Real MeasureTheory

namespace TDCSG.Tensor

noncomputable section

/-- Signed distance along the axis at angle `t`. -/
def proj (t : ℝ) (z : ℂ) : ℝ := z.re * cos t + z.im * sin t

/-- Length of the projected span. -/
def width (s : Finset ℂ) (t : ℝ) : ℝ :=
  if h : s.Nonempty then s.sup' h (proj t) - s.inf' h (proj t) else 0

/-- Half the integral of projected span over unoriented axes. -/
def delta (s : Finset ℂ) : ℝ := (∫ t in (0 : ℝ)..π, width s t) / 2

theorem continuous_width (s : Finset ℂ) : Continuous (width s) := by
  change Continuous (fun t ↦ width s t)
  by_cases h : s.Nonempty
  · simp only [width, dite_eq_left h]
    exact (Continuous.finset_sup'_apply (f := fun z t ↦ proj t z) h
      fun z _ ↦ by unfold proj; fun_prop).sub
        (Continuous.finset_inf'_apply (f := fun z t ↦ proj t z) h
          fun z _ ↦ by unfold proj; fun_prop)
  · simp [width, h, continuous_const]

theorem width_nonneg (s : Finset ℂ) (t : ℝ) : 0 ≤ width s t := by
  unfold width
  split
  next h =>
    obtain ⟨x, hx⟩ := h
    exact sub_nonneg.mpr ((Finset.inf'_le _ hx).trans (Finset.le_sup' _ hx))
  · exact le_rfl

theorem width_mono {s u : Finset ℂ} (h : s ⊆ u) (t : ℝ) : width s t ≤ width u t := by
  by_cases hs : s.Nonempty
  · simp only [width, dite_eq_left hs, dite_eq_left (hs.mono h)]
    exact sub_le_sub (Finset.sup'_mono _ h hs) (Finset.inf'_mono _ h hs)
  · simpa [width, hs] using width_nonneg u t

theorem delta_nonneg (s : Finset ℂ) : 0 ≤ delta s :=
  div_nonneg (intervalIntegral.integral_nonneg pi_pos.le
    fun t _ ↦ width_nonneg s t) (by norm_num)

theorem delta_mono {s u : Finset ℂ} (h : s ⊆ u) : delta s ≤ delta u :=
  div_le_div_of_nonneg_right (intervalIntegral.integral_mono pi_pos.le
    ((continuous_width s).intervalIntegrable _ _) ((continuous_width u).intervalIntegrable _ _)
    (width_mono h)) (by norm_num)

@[simp] theorem delta_empty : delta ∅ = 0 := by simp [delta, width]

@[simp] theorem delta_singleton (x : ℂ) : delta {x} = 0 := by simp [delta, width]

theorem width_pair (x y : ℂ) (t : ℝ) : width {x, y} t = |proj t (x - y)| := by
  have he : proj t (x - y) = proj t x - proj t y := by simp [proj]; ring
  rw [he]
  simp only [width, dite_eq_left (Finset.insert_nonempty _ _),
    Finset.sup'_insert (Finset.singleton_nonempty _),
    Finset.inf'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton, Finset.inf'_singleton]
  rcases le_total (proj t x) (proj t y) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h, min_eq_left h, neg_sub]
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h, min_eq_right h]

theorem integral_abs_proj (z : ℂ) : (∫ t in (0 : ℝ)..π, |proj t z|) = 2 * ‖z‖ := by
  have he (t : ℝ) : |proj t z| = ‖z‖ * |cos (t + -z.arg)| := by
    rw [← abs_of_nonneg (norm_nonneg z), ← abs_mul]
    congr 1
    rw [← sub_eq_add_neg, cos_sub, mul_add, mul_left_comm, Complex.norm_mul_cos_arg,
      mul_left_comm, Complex.norm_mul_sin_arg]
    unfold proj
    ring
  have hp : Function.Periodic (fun t ↦ |cos t|) π := fun t ↦ by simp [cos_add_pi]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right
    (fun t ↦ |cos t|), zero_add, add_comm π, hp.intervalIntegral_add_eq _ (-(π / 2)),
    show -(π / 2) + π = π / 2 by ring]
  have h : (∫ t in -(π / 2)..π / 2, |cos t|) = ∫ t in -(π / 2)..π / 2, cos t := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by linarith [pi_pos])]
    exact fun t ht ↦ abs_of_nonneg (cos_nonneg_of_mem_Icc ht)
  rw [h, integral_cos, sin_neg, sin_pi_div_two]
  ring

@[simp] theorem delta_pair (x y : ℂ) : delta {x, y} = dist x y := by
  simp_rw [delta, width_pair, integral_abs_proj, dist_eq_norm]
  ring

end

end TDCSG.Tensor
