/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.SignedCap
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The support threshold and the radial fold

The gap at a forward collinear point is `axisGap`. A stationary value controls radial
tangency. Its derivative is strictly positive at the support threshold.
-/

@[expose] public noncomputable section

open Real Set

namespace TDCSG.Smoothing.SignedCap

/-- Required squared-radius gap for a point on the positive horizontal ray. -/
def axisGap (R α κ h : ℝ) := 2 * (coord R 0 α κ h - √(radSq R α h))

variable {R d α β κ h : ℝ}

/-- The forward feasibility margin in length units. -/
theorem margin (R d α κ h : ℝ) :
    axisGap R α κ h - d = 2 * (coord R d α κ h - √(radSq R α h)) := by
  unfold axisGap coord
  ring

/-- Derivative of the collinear gap. -/
theorem axisGap_deriv (hα : 0 < α) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hr : 0 < radSq R α h) :
    HasDerivAt (axisGap R α κ)
      ((κ - h * (1 - 1 / √(radSq R α h))) / (α * h * (1 - h))) h := by
  have hp := hh.1
  have hs := sub_pos.mpr hh.2
  have hl := ((hasDerivAt_id' h).const_sub 1).log hs.ne'
  have ht := ((hl.div_const α).const_add (R ^ 2)).sqrt hr.ne'
  have hw := (hl.const_mul (1 - κ)).add (((hasDerivAt_id' h).log hp.ne').const_mul κ)
  have hx := (hw.div_const (2 * α)).const_add (R - 0 / 2)
  have he := (hx.sub ht).const_mul 2
  convert he using 1
  · rfl
  have hv := (sqrt_pos.mpr hr).ne'
  unfold radSq at hv ⊢
  field_simp
  ring

/-- At the support transition the radial derivative still has strict sign. -/
theorem support_slope (hα : 0 < α) (hk : κ ∈ Ioo (0 : ℝ) 1)
    (hr : 0 < radSq R α κ) :
    0 < deriv (axisGap R α κ) κ := by
  rw [(axisGap_deriv hα hk hr).deriv]
  have hp := hk.1
  have hs := sub_pos.mpr hk.2
  rw [show κ - κ * (1 - 1 / √(radSq R α κ)) = κ / √(radSq R α κ) by ring]
  positivity

private theorem small_ratio (R d : ℝ) (hα : 0 < α) (hk : κ ∈ Ioo (0 : ℝ) 1) :
    ∃ h ∈ Ioo (0 : ℝ) κ, coord R d α κ h < 0 := by
  have hp := hk.1
  let v := 2 * α * (|R| + |d| + 1) / κ
  have hv : 0 < v := by unfold v; positivity
  have hu : κ * exp (-v) < κ := mul_lt_of_lt_one_right hp
    (exp_lt_one_iff.mpr (neg_neg_of_pos hv))
  have hl : 0 < κ * exp (-v) := by positivity
  refine ⟨_, ⟨hl, hu⟩, ?_⟩
  have he := log_nonpos (sub_nonneg.mpr (hu.trans hk.2).le)
    (sub_le_self 1 hl.le)
  have hc := log_nonpos hp.le hk.2.le
  have hv' : κ * v = 2 * α * (|R| + |d| + 1) := by unfold v; field_simp
  unfold coord
  rw [log_mul hp.ne' (exp_pos _).ne', log_exp]
  rw [add_comm]
  apply lt_sub_iff_add_lt.mp
  rw [div_lt_iff₀ (by positivity : 0 < 2 * α)]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hk.2.le) he,
    mul_nonpos_of_nonneg_of_nonpos hp.le hc, hv',
    mul_lt_mul_of_pos_left (show R - d / 2 < |R| + |d| + 1 by
      linarith [le_abs_self R, neg_le_abs d, abs_nonneg d]) hα]

/-- If the unconstrained maximizer is too far forward, there is an earlier axis root. -/
theorem axis_root (hα : 0 < α) (hk : κ ∈ Ioo (0 : ℝ) 1)
    (hr : 0 < radSq R α κ) (hd : d ≤ axisGap R α κ κ) :
    ∃ h ∈ Ioc (0 : ℝ) κ, 0 ≤ coord R d α κ h ∧ coord R d α κ h ^ 2 = radSq R α h := by
  obtain ⟨a, ⟨ha, hak⟩, hx⟩ := small_ratio R d hα hk
  have hc : ContinuousOn (axisGap R α κ) (Icc a κ) := by
    have hu : ∀ x ∈ Icc a κ, 1 - x ≠ 0 :=
      fun _ h ↦ (sub_pos.mpr (h.2.trans_lt hk.2)).ne'
    have hl : ∀ x ∈ Icc a κ, x ≠ 0 := fun _ h ↦ (ha.trans_le h.1).ne'
    unfold axisGap coord radSq
    fun_prop (disch := aesop)
  have hlow : axisGap R α κ a ≤ d := by
    linarith only [margin R d α κ a, hx, sqrt_nonneg (radSq R α a)]
  obtain ⟨h, ⟨hl, hu⟩, he⟩ := intermediate_value_Icc hak.le hc (show d ∈ _ from ⟨hlow, hd⟩)
  have he' : coord R d α κ h = √(radSq R α h) := by linarith [margin R d α κ h]
  have ht : radSq R α κ ≤ radSq R α h :=
    add_le_add_right (div_le_div_of_nonneg_right
      (log_le_log (sub_pos.mpr hk.2) (by linarith)) hα.le) _
  refine ⟨h, ⟨ha.trans_le hl, hu⟩, ?_⟩
  rw [he']
  exact ⟨sqrt_nonneg _, sq_sqrt (hr.le.trans ht)⟩

/-- Sharp dichotomy for the full forward support, including equality at the threshold. -/
theorem threshold (hα : 0 < α) (hβ : α < β) (hr : 0 < radSq R α (α / β))
    (hx : 0 ≤ coord R d α (α / β) (α / β)) :
    ∃ X, IsGreatest {x | ∃ y, level R d α β x y} X ∧
      ((∃ y ≠ 0, level R d α β X y) ↔ axisGap R α (α / β) (α / β) < d) := by
  have hp := hα.trans hβ
  have hk : α / β ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, (div_lt_one hp).mpr hβ⟩
  rcases lt_or_ge (axisGap R α (α / β) (α / β)) d with hd | hd
  · have hf : coord R d α (α / β) (α / β) ^ 2 < radSq R α (α / β) := by
      apply (lt_sqrt hx).mp
      linarith only [margin R d α (α / β) (α / β), hd]
    obtain ⟨hs, hy⟩ := forward_support hα hβ hk le_rfl hx hf.le (Or.inl rfl)
    exact ⟨_, hs, fun _ ↦ hd, fun _ ↦ ⟨_, (sqrt_pos.mpr (sub_pos.mpr hf)).ne',
      (hy _).mpr (sq_sqrt (sub_nonneg.mpr hf.le))⟩⟩
  obtain ⟨h, ⟨hl, hu⟩, hc, he⟩ := axis_root hα hk hr hd
  obtain ⟨hs, hy⟩ := forward_support hα hβ ⟨hl, hu.trans_lt hk.2⟩ hu hc he.le (Or.inr he)
  refine ⟨_, hs, ?_, fun hlt ↦ (hd.not_gt hlt).elim⟩
  rintro ⟨y, hn, ht⟩
  exact (hn (sq_eq_zero_iff.mp (by rw [(hy y).mp ht, he, sub_self]))).elim

end TDCSG.Smoothing.SignedCap
