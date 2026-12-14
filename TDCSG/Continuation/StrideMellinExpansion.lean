/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.CotangentSpectrum
import Mathlib.Analysis.PSeries

/-!
# Subtracted cotangent expansion for a periodic row

Subtracting before sorting the integers by residue makes the differences
absolutely summable. No zero-mean or unit-support condition is needed.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset
open scoped Real

namespace TDCSG.Continuation.StrideMellin

variable {N : ℕ} [NeZero N]

/-- The scaled lower imaginary cotangent reading. At zero the totalized cotangent
omits site zero, giving the regular constant term. -/
def reading (a : ZMod N → ℂ) (u : ℝ) : ℂ :=
  π / (N : ℂ) * ∑ j, a j * cot (π * (((j.val : ℂ) - I * u) / N))

/-- Remove the pole and constant at zero, including the residue class of multiples of the period. -/
def corrected (a : ZMod N → ℂ) (u : ℝ) : ℂ :=
  reading a u - I * a 0 / u - reading a 0

/-- One signed difference. At zero only the pole remains. -/
def difference (u : ℝ) (m : ℤ) : ℂ := 1 / ((m : ℂ) - I * u) - 1 / (m : ℂ)

private theorem diff_bound (u : ℝ) (m : ℤ) (hm : m ≠ 0) :
    ‖difference u m‖ ≤ |u| * (1 / (m : ℝ) ^ 2) := by
  have h₁ : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have h₂ : (m : ℂ) - I * u ≠ 0 := by
    intro h
    exact hm (by simpa using congrArg Complex.re h)
  have h₃ : |(m : ℝ)| ≤ ‖(m : ℂ) - I * u‖ := by
    simpa using abs_re_le_norm ((m : ℂ) - I * u)
  have he : difference u m = I * u / (((m : ℂ) - I * u) * m) := by
    unfold difference
    field_simp
    ring
  rw [he, norm_div, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, norm_mul,
    norm_intCast, mul_one_div]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_ne_zero (by exact_mod_cast hm))
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right h₃ (abs_nonneg _)

/-- Absolute convergence on all signed integers, before regrouping. -/
theorem summable_signed (a : ZMod N → ℂ) (u : ℝ) :
    Summable fun m : ℤ ↦ a m * difference u m := by
  obtain ⟨B, hB⟩ := Finite.exists_le fun j ↦ ‖a j‖
  have h₀ := (norm_nonneg _).trans (hB 0)
  have hs := ((Real.summable_one_div_int_pow.mpr one_lt_two).mul_left |u|).mul_left B
  refine (hs.of_norm_bounded (f := fun m : ℤ ↦ if m = 0 then (0 : ℂ)
    else a m * difference u m) ?_).congr_cofinite ?_
  · intro m
    split_ifs with hm
    · simp [hm]
    rw [norm_mul]
    exact mul_le_mul (hB _) (diff_bound u m hm) (norm_nonneg _) h₀
  · filter_upwards [show ∀ᶠ m : ℤ in cofinite, m ≠ 0 by
      simp only [Int.cofinite_eq, eventually_sup, eventually_atBot, eventually_atTop]
      exact ⟨⟨-1, by omega⟩, ⟨1, by omega⟩⟩] with m hm
    exact ite_eq_right hm

private def classes (N : ℕ) [NeZero N] : ZMod N × ℤ ≃ ℤ :=
  Equiv.ofBijective (fun p ↦ (p.1.val : ℤ) + N * p.2) (by
    constructor
    · rintro ⟨a, m⟩ ⟨b, n⟩ h
      change (a.val : ℤ) + N * m = (b.val : ℤ) + N * n at h
      have hab : a = b := by simpa using congrArg (fun k : ℤ ↦ (k : ZMod N)) h
      subst b
      exact Prod.ext rfl (mul_left_cancel₀ (by exact_mod_cast NeZero.ne N) (add_left_cancel h))
    · intro k
      let a : ZMod N := k
      obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (a.val : ℤ) k N).mp
        (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])
      exact ⟨(a, m), by change (a.val : ℤ) + N * m = k; rw [← hm]; ring⟩)

private theorem split_signed {f : ℤ → ℂ} (h : Summable f) :
    (∑' m, f m) = f 0 + ∑' n : ℕ, (f (-(↑n + 1)) + f (↑n + 1)) := by
  have hp : Summable (fun n : ℕ ↦ f (↑n + 1)) := h.comp_injective (by
    intro n m hnm
    exact_mod_cast add_right_cancel hnm)
  have hn : Summable (fun n : ℕ ↦ f (-(↑n + 1))) := h.comp_injective (by
    intro n m hnm
    exact_mod_cast add_right_cancel (neg_injective hnm))
  rw [tsum_of_add_one_of_neg_add_one hp hn, hn.tsum_add hp]
  ring

private theorem regular_cot {z : ℂ} (h : z = 0 ∨ z ∈ integerComplement) :
    Summable (cotTerm z) ∧ ∑' n, cotTerm z n = π * cot (π * z) - 1 / z := by
  rcases h with rfl | hz
  · have he (n : ℕ) : cotTerm 0 n = 0 := by
      rw [cotTerm, zero_sub, zero_add, div_neg, neg_add_cancel]
    simp [show cotTerm 0 = fun _ ↦ 0 from funext he, Complex.cot]
  exact ⟨summable_cotTerm hz, (cot_series_rep' hz).symm⟩

private theorem site_regular (j : ZMod N) (u : ℝ) :
    ((j.val : ℂ) - I * u) / N = 0 ∨ ((j.val : ℂ) - I * u) / N ∈ integerComplement := by
  by_cases hu : u = 0
  · subst u
    by_cases hj : j = 0
    · simp [hj]
    right
    rintro ⟨m, hm⟩
    simp only [ofReal_zero, mul_zero, sub_zero] at hm
    have hd : (N : ℤ) ∣ j.val := by
      refine ⟨m, ?_⟩
      have he := (eq_div_iff (NeZero.ne (N : ℂ))).mp hm
      rw [mul_comm] at he
      exact_mod_cast he.symm
    exact hj (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd)
  right
  rintro ⟨m, hm⟩
  have hi : -u / (N : ℝ) = 0 := by
    simpa only [div_natCast_im, sub_im, natCast_im, mul_im, I_re, I_im, ofReal_im,
      ofReal_re, zero_mul, one_mul, zero_add, zero_sub, intCast_im] using
      congrArg Complex.im hm.symm
  exact hu (neg_eq_zero.mp ((div_eq_zero_iff.mp hi).resolve_right (NeZero.ne _)))

private theorem site_sum (j : ZMod N) (u : ℝ) :
    (∑' m : ℤ, difference u (classes N (j, m))) =
      π / (N : ℂ) * (cot (π * (((j.val : ℂ) - I * u) / N)) - cot (π * (j.val / (N : ℂ)))) := by
  let x : ℂ := ((j.val : ℂ) - I * u) / N
  let y : ℂ := j.val / (N : ℂ)
  obtain ⟨sx, hx⟩ := regular_cot (z := x) (site_regular j u)
  obtain ⟨sy, hy⟩ := regular_cot (z := y) (by simpa [y] using site_regular j 0)
  have hs : Summable (fun m : ℤ ↦ difference u (classes N (j, m))) := by
    have hd : Summable (difference u) := by
      simpa using summable_signed (N := N) (fun _ ↦ 1) u
    exact hd.comp_injective (fun _ _ he ↦ congrArg Prod.snd ((classes N).injective he))
  have ht (k : ℤ) : difference u (classes N (j, k)) =
      (N : ℂ)⁻¹ * (1 / (x + k) - 1 / (y + k)) := by
    change difference u ((j.val : ℤ) + N * k) = _
    rw [difference, mul_sub, one_div, one_div, one_div, one_div, ← mul_inv, ← mul_inv]
    push_cast
    have hN : (N : ℂ) ≠ 0 := NeZero.ne _
    congr 2 <;> dsimp [x, y] <;> field_simp
    ring
  have hp (n : ℕ) :
      difference u (classes N (j, -(↑n + 1))) + difference u (classes N (j, ↑n + 1)) =
        (N : ℂ)⁻¹ * (cotTerm x n - cotTerm y n) := by
    simp only [ht, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, cotTerm,
      ← sub_eq_add_neg]
    ring
  rw [split_signed hs]
  simp only [hp, ht 0, Int.cast_zero, add_zero, tsum_mul_left, sx.tsum_sub sy, hx, hy]
  change _ = π / (N : ℂ) * (cot (π * x) - cot (π * y))
  ring

/-- The full finite cotangent difference is the absolutely convergent signed sum. -/
theorem signed_sum (a : ZMod N → ℂ) (u : ℝ) :
    (∑' m : ℤ, a m * difference u m) = reading a u - reading a 0 := by
  let f (m : ℤ) := a m * difference u m
  have hs := (classes N).summable_iff.mpr (summable_signed a u)
  rw [← (classes N).tsum_eq f, show (∑' p, f (classes N p)) =
    ∑' j : ZMod N, ∑' k : ℤ, f (classes N (j, k)) from hs.tsum_prod, tsum_fintype]
  have hc (j : ZMod N) (k : ℤ) : (classes N (j, k) : ZMod N) = j := by
    change (((j.val : ℤ) + N * k : ℤ) : ZMod N) = _
    simp
  simp only [f, hc, tsum_mul_left, site_sum, reading, ofReal_zero, mul_zero, sub_zero,
    mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

/-- Both tails can be summed separately after removal of the zero term. -/
theorem paired_sum (a : ZMod N → ℂ) (u : ℝ) :
    corrected a u = (∑' n : ℕ, a (-(↑(n + 1) : ZMod N)) * difference u (-(↑n + 1))) +
      ∑' n : ℕ, a (↑(n + 1) : ZMod N) * difference u (↑n + 1) := by
  have hh := signed_sum a u
  let f (m : ℤ) := a m * difference u m
  have hs : Summable f := summable_signed a u
  have hp : Summable (fun n : ℕ ↦ f (↑n + 1)) := hs.comp_injective (by
    intro n m hnm
    exact_mod_cast add_right_cancel hnm)
  have hn : Summable (fun n : ℕ ↦ f (-(↑n + 1))) := hs.comp_injective (by
    intro n m hnm
    exact_mod_cast add_right_cancel (neg_injective hnm))
  rw [tsum_of_add_one_of_neg_add_one hp hn] at hh
  dsimp only [f] at hh
  have hd : difference u 0 = I / u := by
    simp only [difference, Int.cast_zero, zero_sub, div_zero, sub_zero]
    rw [div_neg, div_eq_mul_inv, mul_inv, inv_I]
    ring
  simp only [hd, Int.cast_zero, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one] at hh
  simp only [corrected, Nat.cast_add, Nat.cast_one]
  linear_combination -hh

end TDCSG.Continuation.StrideMellin
