/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.Torus
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! # Separated phase cuts in a golden rotation -/

@[expose] public noncomputable section

open TDCSG.Suspension

namespace TDCSG.Tiling.GoldenLeak

variable {r s t : ℕ}

/-- Phase at which the prefix of length `k` changes. -/
def cut (k : ℕ) : ℝ := Int.fract (-(k * alpha))

private theorem lower {j : ℕ} (hj : 0 < j) (p : ℤ) :
    1 ≤ |j * alpha - p| * (3 * j) := by
  have ha := alpha_mem_Ioo.1
  have hb := alpha_mem_Ioo.2
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  by_cases hp : 1 ≤ |j * alpha - p|
  · exact one_le_mul_of_one_le_of_one_le hp (by linarith)
  have h₁ : (0 : ℝ) ≤ p := by
    by_contra! hl
    have h : p ≤ -1 := by
      have : p < 0 := by exact_mod_cast hl
      omega
    have h' : (p : ℝ) ≤ -1 := by exact_mod_cast h
    nlinarith [le_abs_self (j * alpha - p)]
  have h₂ : (p : ℝ) ≤ j := by
    by_contra! hu
    have h : (j : ℤ) + 1 ≤ p := by
      have : (j : ℤ) < p := by exact_mod_cast hu
      omega
    have h' : (j : ℝ) + 1 ≤ p := by exact_mod_cast h
    nlinarith [neg_le_abs (j * alpha - p)]
  have hsq : alpha ^ 2 + alpha = 1 := by
    have := Real.goldenRatio_pos
    rw [alpha]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have he : (j * alpha - p) * (j * (alpha + 1) + p) =
      (↑((j : ℤ) ^ 2 - p * j - p ^ 2) : ℝ) := by
    push_cast
    linear_combination (j : ℝ) ^ 2 * hsq
  have hpos : 0 < j * (alpha + 1) + (p : ℝ) := by positivity
  have hne : ((j : ℤ) ^ 2 - p * j - p ^ 2) ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at he
    exact (mul_ne_zero (sub_ne_zero.mpr ((alpha_irrational.natCast_mul hj.ne').ne_int p))
      hpos.ne') he
  have h : (1 : ℝ) ≤ |↑((j : ℤ) ^ 2 - p * j - p ^ 2)| := by
    exact_mod_cast Int.one_le_abs hne
  rw [← he, abs_mul, abs_of_pos hpos] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _))

private theorem gap (h : s ≠ t) (hs : s ≤ r) (ht : t ≤ r) (p : ℤ) :
    1 ≤ |cut s - cut t + p| * (3 * r) := by
  have aux (u v : ℕ) (huv : u < v) (hv : v ≤ r) (z : ℤ) :
      1 ≤ |cut u - cut v + z| * (3 * r) := by
    have he : cut u - cut v + z =
        ↑(v - u : ℕ) * alpha - ↑(⌊-(u * alpha)⌋ - ⌊-(v * alpha)⌋ - z) := by
      unfold cut Int.fract
      rw [Nat.cast_sub huv.le]
      push_cast
      ring
    rw [he]
    exact (lower (Nat.sub_pos_of_lt huv) _).trans (mul_le_mul_of_nonneg_left
      (by gcongr; omega) (abs_nonneg _))
  rcases lt_or_gt_of_ne h with h' | h'
  · exact aux _ _ h' ht p
  have h' := aux _ _ h' hs (-p)
  rwa [Int.cast_neg, show cut t - cut s + -(p : ℝ) = -(cut s - cut t + p) by ring,
    abs_neg] at h'

theorem cut_injective : Function.Injective cut := by
  intro s t h
  by_contra hne
  have := gap hne (le_max_left _ _) (le_max_right _ _) 0
  norm_num [h] at this

@[simp] theorem cut_zero : cut 0 = 0 := by simp [cut]

theorem cut_pos (ht : 0 < t) : 0 < cut t :=
  lt_of_le_of_ne (Int.fract_nonneg _) (by rw [← cut_zero]; exact cut_injective.ne ht.ne)

theorem cut_lt_one (t : ℕ) : cut t < 1 := Int.fract_lt_one _

/-- A single prefix length `l` separates every pair of distinct cuts in the
initial block by a third cut. Its own cut is outside the entire block. -/
def Separates (r l : ℕ) : Prop :=
  r ≤ l ∧
    (∀ s t, 0 < s → s ≤ r → 0 < t → t ≤ r → cut s < cut t →
      ∃ j ≤ l, cut s < cut j ∧ cut j < cut t) ∧
    ((∀ t, 0 < t → t ≤ r → cut l < cut t) ∨
      ∀ t, 0 < t → t ≤ r → cut t < cut l)

private theorem translated {u q : ℕ} {p : ℤ} {d : ℝ} (he : d = p - q * alpha)
    (hl : 0 ≤ cut u + d) (hu : cut u + d < 1) :
    cut (u + q) = cut u + d := by
  have h : cut u + d = -(↑(u + q : ℕ) * alpha) + ↑(p - ⌊-(u * alpha)⌋) := by
    rw [he, cut, Int.fract]
    push_cast
    ring
  conv_rhs => rw [← Int.fract_eq_self.mpr (And.intro hl hu), h, Int.fract_add_intCast]
  rfl

/-- The last cut can be taken at twice a Dirichlet denominator. This avoids
restricting register lengths to the record minima of the rotation. -/
theorem exists_separates (hr : 0 < r) : ∃ l ≤ 12 * r, Separates r l := by
  obtain ⟨q, hq, hqr, ha⟩ :=
    Real.exists_nat_abs_mul_sub_round_le alpha (show 0 < 6 * r by omega)
  let p := round (q * alpha)
  let d := p - q * alpha
  have hd : d ≠ 0 := sub_ne_zero.mpr ((alpha_irrational.natCast_mul hq.ne').ne_int p).symm
  have herr : 2 * |d| * (3 * r) < 1 := by
    rw [show |d| = |q * alpha - ↑p| from abs_sub_comm _ _]
    have h := (le_div_iff₀ (by positivity)).mp ha
    push_cast at h
    nlinarith only [h, abs_pos.mpr (sub_ne_zero.mpr
      ((alpha_irrational.natCast_mul hq.ne').ne_int p))]
  have hmain (z : ℝ) (h : 1 ≤ z * (3 * r)) : 2 * |d| < z :=
    lt_of_mul_lt_mul_right (herr.trans_le h) (by positivity)
  have hlength : r < q := by
    have h := lower hq p
    rw [abs_sub_comm] at h
    by_contra! h'
    have h'' := h.trans (mul_le_mul_of_nonneg_left
      (show (3 : ℝ) * q ≤ 3 * r by gcongr) (abs_nonneg _))
    linarith [hmain |d| h'', abs_nonneg d]
  have inside (t : ℕ) (ht : 0 < t) (ht' : t ≤ r) :
      2 * |d| < cut t ∧ cut t < 1 - 2 * |d| := by
    have hl := gap ht.ne' ht' (Nat.zero_le r) 0
    have hu := gap ht.ne (Nat.zero_le r) ht' 1
    rw [cut_zero, sub_zero, Int.cast_zero, add_zero, abs_of_pos (cut_pos ht)] at hl
    rw [cut_zero, Int.cast_one, abs_of_pos (by linarith [cut_lt_one t])] at hu
    exact ⟨hmain _ hl, by linarith [hmain _ hu]⟩
  have had := le_abs_self d
  have hbd := neg_le_abs d
  refine ⟨q + q, by omega, by omega, ?_, ?_⟩
  · intro s t hs hs' ht ht' hst
    have hsep := gap (cut_injective.ne_iff.mp hst.ne) hs' ht' 0
    rw [Int.cast_zero, add_zero, abs_of_neg (sub_neg.mpr hst)] at hsep
    have h := hmain _ hsep
    rcases hd.lt_or_gt with hn | hp
    · refine ⟨t + q, by omega, ?_⟩
      rw [translated (p := p) (d := d) rfl (by linarith [(inside t ht ht').1])
        (by linarith [cut_lt_one t])]
      constructor <;> linarith
    · refine ⟨s + q, by omega, ?_⟩
      rw [translated (p := p) (d := d) rfl (by linarith [cut_pos hs])
        (by linarith [(inside s hs hs').2])]
      constructor <;> linarith
  · have h := inside 1 Nat.one_pos hr
    rcases hd.lt_or_gt with hn | hp
    · right
      have he : 1 + 2 * d = ↑(1 + 2 * p : ℤ) - ↑(q + q : ℕ) * alpha := by
        unfold d
        push_cast
        ring
      have hz := translated (u := 0) he (by rw [cut_zero]; linarith)
        (by rw [cut_zero]; linarith)
      rw [zero_add, cut_zero, zero_add] at hz
      intro t ht ht'
      linarith [(inside t ht ht').2]
    · left
      have he : 2 * d = ↑(2 * p : ℤ) - ↑(q + q : ℕ) * alpha := by
        unfold d
        push_cast
        ring
      have hz := translated (u := 0) he (by rw [cut_zero]; linarith)
        (by rw [cut_zero]; linarith)
      rw [zero_add, cut_zero, zero_add] at hz
      intro t ht ht'
      linarith [(inside t ht ht').1]

end TDCSG.Tiling.GoldenLeak
