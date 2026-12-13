/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.HexagonVertices
import Mathlib.Tactic.FinCases

/-!
# Width of the necklace

The axial tips and the horizontal sides compete for the supporting line.
The two lens corners never increase the maximum.
-/

@[expose] public section

open Real TDCSG.Continuation

namespace TDCSG.Tensor

noncomputable section

private theorem max_abs_pm (x y : ℝ) : max |x + y| |x - y| = |x| + |y| := by
  apply le_antisymm (max_le (abs_add_le _ _) (abs_sub _ _))
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]
    exact (le_abs_self _).trans (le_max_left _ _)
  · rw [abs_of_nonneg hx, abs_of_nonpos hy, ← sub_eq_add_neg]
    exact (le_abs_self _).trans (le_max_right _ _)
  · rw [abs_of_nonpos hx, abs_of_nonneg hy, show -x + y = -(x - y) by ring]
    exact (neg_le_abs _).trans (le_max_right _ _)
  · rw [abs_of_nonpos hx, abs_of_nonpos hy, ← neg_add]
    exact (neg_le_abs _).trans (le_max_left _ _)

private theorem sum_abs_pm (x y : ℝ) : |x + y| + |x - y| = 2 * max |x| |y| := by
  rw [← max_abs_pm, show x + y + (x - y) = 2 * x by ring,
    show x + y - (x - y) = 2 * y by ring, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (mul_max_of_nonneg _ _ (by norm_num)).symm

private def support (t : ℝ) : ℝ :=
  max (√5 * |cos t|) (hexA * |cos t| + hexB * |sin t|)

private theorem support_eq (t : ℝ) :
    support t = max |proj t (hexVertex 3)| (max |proj t (hexVertex 2)| |proj t (hexVertex 4)|) := by
  rw [proj_hex_three, proj_hex_two, proj_hex_four, abs_neg, abs_neg, abs_neg, max_abs_pm,
    abs_mul, abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_of_pos hexA_pos,
    abs_of_pos hexB_pos]
  rfl

private theorem hex_bound (t : ℝ) (k : Fin 5) : |proj t (hexVertex k)| ≤ support t := by
  have h : |tan (π / 5) * sin t| ≤ support t := by
    have ht : 0 ≤ tan (π / 5) := tan_nonneg_of_nonneg_of_le_pi_div_two
      (by positivity) (by linarith [pi_pos])
    rw [abs_mul, abs_of_nonneg ht]
    exact le_max_of_le_right ((mul_le_mul_of_nonneg_right hex_tan_le (abs_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg hexA_pos.le (abs_nonneg _))))
  fin_cases k
  · exact (congrArg abs (proj_hex_zero t)).le.trans h
  · change |proj t (hexVertex 1)| ≤ support t
    rw [proj_hex_one, abs_neg]
    exact h
  · rw [support_eq]
    exact le_max_of_le_right (le_max_left _ _)
  · rw [support_eq]
    exact le_max_left _ _
  · rw [support_eq]
    exact le_max_of_le_right (le_max_right _ _)

private theorem proj_neg (t : ℝ) (z : ℂ) : proj t (-z) = -proj t z := by simp [proj]; ring

private theorem hex_range (t : ℝ) {x : ℂ} (h : x ∈ fiveNecklace) :
    |proj t x| ≤ support t := by
  rcases h with ⟨k, rfl⟩ | ⟨_, ⟨k, rfl⟩, rfl⟩
  · exact hex_bound t k
  rw [proj_neg, abs_neg]
  exact hex_bound t k

private theorem hex_support (t : ℝ) :
    width fiveNecklace_finite.toFinset t = 2 * support t := by
  let s := fiveNecklace_finite.toFinset
  have hm (k : Fin 5) : hexVertex k ∈ s := fiveNecklace_finite.mem_toFinset.mpr (.inl ⟨k, rfl⟩)
  have hn (k : Fin 5) : -hexVertex k ∈ s :=
    fiveNecklace_finite.mem_toFinset.mpr (.inr ⟨_, ⟨k, rfl⟩, rfl⟩)
  have h : s.Nonempty := ⟨_, hm 0⟩
  rw [width, dite_eq_left h]
  have hu : ∀ x ∈ s, |proj t x| ≤ support t :=
    fun _ hx ↦ hex_range t (fiveNecklace_finite.mem_toFinset.mp hx)
  have h₁ := Finset.sup'_le h (f := proj t) fun x hx ↦ (abs_le.mp (hu x hx)).2
  have h₂ := Finset.le_inf' h (f := proj t) fun x hx ↦ (abs_le.mp (hu x hx)).1
  have hp (k : Fin 5) : |proj t (hexVertex k)| ≤ s.sup' h (proj t) := by
    rw [abs_le]
    have hh := Finset.le_sup' (proj t) (hn k)
    rw [proj_neg] at hh
    exact ⟨neg_le.mp hh, Finset.le_sup' _ (hm k)⟩
  have hq (k : Fin 5) : |proj t (hexVertex k)| ≤ -s.inf' h (proj t) := by
    rw [abs_le, neg_neg]
    have hh := Finset.inf'_le (proj t) (hn k)
    rw [proj_neg] at hh
    exact ⟨Finset.inf'_le _ (hm k), by linarith⟩
  have ha : support t ≤ s.sup' h (proj t) := by
    rw [support_eq]
    exact max_le (hp 3) (max_le (hp 2) (hp 4))
  have hb : support t ≤ -s.inf' h (proj t) := by
    rw [support_eq]
    exact max_le (hq 3) (max_le (hq 2) (hq 4))
  change s.sup' h (proj t) - s.inf' h (proj t) = _
  linarith

/-- The projected span is a sum of absolute projections of three edges. -/
theorem width_necklace (t : ℝ) :
    width fiveNecklace_finite.toFinset t =
      2 * hexA * |cos t| + |hexC * cos t + hexB * sin t| + |hexC * cos t - hexB * sin t| := by
  rw [hex_support, add_assoc, sum_abs_pm, abs_mul, abs_mul, abs_of_pos hexC_pos,
    abs_of_pos hexB_pos, support]
  rw [show √5 * |cos t| = hexA * |cos t| + hexC * |cos t| by unfold hexC; ring,
    max_add_add_left, mul_add]
  ring

end

end TDCSG.Tensor
