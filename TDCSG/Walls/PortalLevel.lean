/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.Portal

/-!
# Portal levels recur at bounded gaps

For every positive tolerance there is an integer `K`, independent of the
window centre, such that each integer lies within `K` of a portal level.
At that level any edge with two non-leaf endpoints passes through one of
the four tip neighbourhoods.
-/

@[expose] public section

open Complex TDCSG.CriticalRadius
open scoped goldenRatio

namespace TDCSG.Five.Label

local notation "R" => criticalRadius 5

variable {x : ℂ} {m : ℤ} {ε : ℝ}

private theorem left_portal {n : Label} (hw : weight n = 0) (hm : n 0 = m) {j : Fin 5}
    (hj : j = 1 ∨ j = 4) (ht : ‖x - proj n - portalTip j‖ < ε) :
    IsPortal x ε m n := by
  have he : ‖proj n - (x + -portalTip j)‖ < ε := by
    rw [norm_sub_rev, show x + -portalTip j - proj n = x - proj n - portalTip j by abel]
    exact ht
  rcases hj with rfl | rfl
  · exact ⟨hw, hm, 0, he⟩
  · exact ⟨hw, hm, 1, he⟩

private theorem right_portal {n : Label} (hw : weight n = 0) (hm : n 0 = m) {j : Fin 5}
    (hj : j = 1 ∨ j = 4) (ht : ‖proj n + 1 - x - portalTip j‖ < ε) :
    IsPortal x ε m n := by
  rw [show proj n + 1 - x - portalTip j = proj n - (x + (portalTip j - 1)) by abel] at ht
  rcases hj with rfl | rfl
  · exact ⟨hw, hm, 2, ht⟩
  · exact ⟨hw, hm, 3, ht⟩

private theorem portalLevel_of_far (hε : 0 < ε)
    (h : ∀ p : ℤ, (φ - 1 / 2) / 2 - min (1 / 8) (ε ^ 2 / 2) <
      |(1 + φ / 2) * m + (1 / 2 - x.re) + (φ - 1 / 2) * p|) :
    PortalLevel x ε m := by
  rintro n hm ⟨hw, -, hlo, hhi⟩ havoid
  have hmid := h (n 1 + n 4)
  have he : (1 + φ / 2) * m + (1 / 2 - x.re) +
      (φ - 1 / 2) * (((n 1 + n 4 : ℤ) : ℝ)) = (proj n).re - x.re + 1 / 2 := by
    rw [re_proj n hw, hm]
    push_cast
    ring
  rw [he, lt_abs] at hmid
  rcases hmid with hpos | hneg
  · right
    intro w hneigh
    rcases centerGraph_adj.mp hneigh with ⟨h0, -⟩ | ⟨-, ⟨j, hj⟩, hwin, -⟩
    · simp [hw] at h0
    have hwe : w = n + basis 0 - basis j := by rw [hj, add_sub_cancel_right]
    by_cases hj0 : j = 0
    · rw [hwe, hj0, add_sub_cancel_right]
    rw [InWindow, map_add, proj_basis, dir_zero] at hhi
    rw [InWindow, hwe, map_sub, map_add, proj_basis, proj_basis, dir_zero,
      sub_right_comm] at hwin
    obtain ⟨hd, ht⟩ := near_portalTip hε hj0 hhi hwin (by rw [sub_re, add_re, one_re]; linarith)
    exact (havoid (right_portal hw hm hd ht)).elim
  · left
    intro w hneigh
    rcases centerGraph_adj.mp hneigh with ⟨-, ⟨j, rfl⟩, -, hwin⟩ | ⟨h0, ⟨j, hj⟩, -⟩
    · by_cases hj0 : j = 0
      · rw [hj0]
      rw [InWindow, norm_sub_rev] at hlo
      rw [InWindow, map_add, proj_basis, norm_sub_rev, ← sub_sub] at hwin
      obtain ⟨hd, ht⟩ := near_portalTip hε hj0 hlo hwin (by rw [sub_re]; linarith)
      exact (havoid (left_portal hw hm hd ht)).elim
    · have := congrArg weight hj
      simp [hw, h0] at this

/-- Every integer is within a uniformly bounded distance of a portal level.
The gap bound depends only on the tolerance. -/
theorem exists_portalLevel (hε : 0 < ε) :
    ∃ K : ℕ, ∀ (x : ℂ) (k : ℤ), ∃ m : ℤ, |m - k| ≤ K ∧ PortalLevel x ε m := by
  have hL : 0 < φ - 1 / 2 := by linarith [Real.one_lt_goldenRatio]
  have hrot : (1 + φ / 2) / (φ - 1 / 2) = φ := by
    rw [div_eq_iff hL.ne']
    linear_combination (-1 : ℝ) * Real.goldenRatio_sq
  have hη : 0 < min (1 / 8) (ε ^ 2 / 2) := by positivity
  obtain ⟨K, hK⟩ := exists_abs_le_forall_lt_abs_add_mul hL hη
    (hrot ▸ Real.goldenRatio_irrational)
  refine ⟨K, fun x k ↦ ?_⟩
  obtain ⟨i, hi, h⟩ := hK (1 / 2 - x.re) k
  exact ⟨k + i, by simpa using hi, portalLevel_of_far hε (fun p ↦ by simpa using h p)⟩

end TDCSG.Five.Label
