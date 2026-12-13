/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.Perimeter

/-!
# Finite samples of two disks

A finite net for the union approximates all its supporting lines at once.
-/

@[expose] public section

open TDCSG.Supercritical Real Metric

namespace TDCSG.Tensor

variable {r ε : ℝ} {O : Set ℂ} {s : Finset ℂ}

private theorem proj_diff_le (t : ℝ) (z w : ℂ) :
    proj t z - proj t w ≤ dist z w := by
  have he : proj t z - proj t w = ‖z - w‖ * cos (t - (z - w).arg) := by
    rw [cos_sub, mul_add, mul_left_comm, Complex.norm_mul_cos_arg,
      mul_left_comm, Complex.norm_mul_sin_arg]
    simp [proj]
    ring
  rw [he, dist_eq_norm]
  exact mul_le_of_le_one_right (norm_nonneg _) (cos_le_one _)

private theorem proj_disk (t : ℝ) {z : ℂ} (hz : z ∈ closedUnion r) :
    |proj t z| ≤ r + |cos t| := by
  have h (w : ℂ) (hd : dist z w ≤ r) (hw : |proj t w| = |cos t|) :
      |proj t z| ≤ r + |cos t| := by
    have h₁ := proj_diff_le t z w
    have h₂ := proj_diff_le t w z
    rw [dist_comm] at h₂
    rw [← hw]
    exact abs_le.mpr ⟨by linarith [neg_le_abs (proj t w)], by linarith [le_abs_self (proj t w)]⟩
  rcases hz with hz | hz
  · exact h leftCenter hz (by simp [proj, leftCenter])
  · exact h rightCenter hz (by simp [proj, rightCenter])

private theorem support_disk (hr : 0 ≤ r) (t : ℝ) :
    ∃ z ∈ closedUnion r, proj t z = r + |cos t| := by
  let u := (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  have hu : ‖u‖ = r := by simp [u, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]
  have hp : proj t u = r := by
    simp [u, proj, Complex.exp_ofReal_mul_I, -Complex.ofReal_cos, -Complex.ofReal_sin]
    nlinarith [congrArg (fun x ↦ r * x) (sin_sq_add_cos_sq t)]
  rcases le_total 0 (cos t) with ht | ht
  · refine ⟨rightCenter + u, .inr ?_, ?_⟩
    · change dist (rightCenter + u) rightCenter ≤ r
      simp [dist_eq_norm, hu]
    · rw [abs_of_nonneg ht]
      simp [rightCenter, proj] at hp ⊢
      linarith
  · refine ⟨leftCenter + u, .inl ?_, ?_⟩
    · change dist (leftCenter + u) leftCenter ≤ r
      simp [dist_eq_norm, hu]
    · rw [abs_of_nonpos ht]
      simp [leftCenter, proj] at hp ⊢
      linarith

/-- The width of the stadium dominates the width of each sample. -/
theorem width_le_stadium (hr : 0 ≤ r) (hs : (↑s : Set ℂ) ⊆ closedUnion r) (t : ℝ) :
    width s t ≤ 2 * (r + |cos t|) := by
  unfold width
  split
  next h =>
    have h₁ := Finset.sup'_le h (f := proj t) fun z hz ↦ (abs_le.mp (proj_disk t (hs hz))).2
    have h₂ := Finset.le_inf' h (f := proj t) fun z hz ↦ (abs_le.mp (proj_disk t (hs hz))).1
    linarith
  · positivity

/-- A finite sample of the dense set can approximate every supporting line. -/
theorem stadium_sample (hr : 0 ≤ r) (ho : closedUnion r ⊆ closure O) (he : 0 < ε) :
    ∃ s : Finset ℂ, (↑s : Set ℂ) ⊆ O ∧
      ∀ t, 2 * (r + |cos t|) - 2 * ε ≤ width s t := by
  classical
  have hk : IsCompact (closedUnion r) :=
    (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  have hcov : closedUnion r ⊆ ⋃ x : O, ball (x : ℂ) ε := by
    intro z hz
    obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.mp (ho hz) ε he
    exact Set.mem_iUnion.mpr ⟨⟨w, hw⟩, mem_ball.mpr hd⟩
  obtain ⟨u, hu⟩ := hk.elim_finite_subcover (fun x : O ↦ ball (x : ℂ) ε)
    (fun _ ↦ isOpen_ball) hcov
  let s := u.image (Subtype.val : O → ℂ)
  refine ⟨s, ?_, ?_⟩
  · intro w hw
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw
    exact x.property
  intro t
  obtain ⟨z, hz, hzt⟩ := support_disk hr t
  have hn : -z ∈ closedUnion r := by
    change dist z (-1) ≤ r ∨ dist z 1 ≤ r at hz
    change dist (-z) (-1) ≤ r ∨ dist (-z) 1 ≤ r
    rw [dist_neg_neg, show dist (-z) 1 = dist z (-1) by
      simpa using dist_neg_neg z (-1 : ℂ)]
    exact hz.symm
  obtain ⟨x, hx, hx'⟩ := Set.mem_iUnion₂.mp (hu hz)
  obtain ⟨y, hy, hy'⟩ := Set.mem_iUnion₂.mp (hu hn)
  have h₁ := (proj_diff_le t z x).trans_lt (mem_ball.mp hx')
  have h₂ := (proj_diff_le t y (-z)).trans_lt (by rw [dist_comm]; exact mem_ball.mp hy')
  have hneg : proj t (-z) = -proj t z := by simp [proj]; ring
  have hxs : (x : ℂ) ∈ s := Finset.mem_image_of_mem _ hx
  have hys : (y : ℂ) ∈ s := Finset.mem_image_of_mem _ hy
  rw [width, dite_eq_left (show s.Nonempty from ⟨_, hxs⟩)]
  linarith [Finset.le_sup' (proj t) hxs, Finset.inf'_le (proj t) hys]

end TDCSG.Tensor
