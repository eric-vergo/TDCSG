/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareBoundaryRanks

/-!
# Two exact triangular hulls for the first correction
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift Finset
open scoped ComplexConjugate

namespace TDCSG.Physics.ActionReadout.Square.Census.Boundary

/-- The angle appearing in the Fourier coefficient for one pair. -/
def angle (n : Counts) (j : Fin 15) : Fin 8 := ∑ i, n i • (-pattern j i)

def horizontal (n : Counts) : ℤ := ∑ j, X (angle n j)
def vertical (n : Counts) : ℤ := ∑ j, Y (angle n j)

theorem amplitude_coordinates (n : Counts) :
    (amplitude n).re = horizontal n ∧ (amplitude n).im = vertical n := by
  have he (j : Fin 15) : 4 * angle n j = 0 := by
    have ht (i : Site) : 4 * -pattern j i = 0 :=
      (diagonal_conditions (-leading j).property).1 i
    simp only [angle, mul_sum, mul_smul_comm, ht, smul_zero, sum_const_zero]
  have hc (j : Fin 15) : phase n (-leading j) = root (angle n j) := rfl
  simp [amplitude, hc, Complex.re_sum, Complex.im_sum, horizontal, vertical,
    fun j ↦ (coordinates _ (he j)).1, fun j ↦ (coordinates _ (he j)).2]

/-- Side inequalities in integer coordinates. -/
def inside (n : Counts) : Prop :=
  let x := horizontal n
  let y := vertical n
  if (∑ i, n i) % 2 = 0 then -5 ≤ x ∧ 5 * |y| ≤ 2 * (15 - x)
  else x ≤ 5 ∧ 7 * |y| ≤ 5 * (x + 9)

instance (n : Counts) : Decidable (inside n) := by unfold inside; infer_instance

set_option maxHeartbeats 4000000 in
-- The kernel evaluates the signed sums of fifteen pairs on all 1024 residue vectors.
theorem inside_normalized (r : Fin 5 → Fin 4) : inside (normalized r) := by
  have h : ∀ a b c d e : Fin 4, inside (normalized ![a, b, c, d, e]) := by
    decide +kernel
  have he : r = ![r 0, r 1, r 2, r 3, r 4] := by funext i; fin_cases i <;> rfl
  rw [he]
  exact h _ _ _ _ _

/-- Minimum real pairing in direction z. -/
def support (p : ℕ) (z : ℂ) : ℝ :=
  if p % 2 = 0 then min (15 * z.re) (-5 * z.re - 8 * |z.im|)
  else min (-9 * z.re) (5 * z.re - 10 * |z.im|)

theorem support_le {n : Counts} (h : inside n) (z : ℂ) :
    support (∑ i, n i) z ≤ (amplitude n * z).re := by
  rw [Complex.mul_re, (amplitude_coordinates n).1, (amplitude_coordinates n).2]
  have hb := (le_abs_self ((vertical n : ℝ) * z.im)).trans_eq (abs_mul _ _)
  apply le_trans _ (sub_le_sub_left hb _)
  unfold support
  unfold inside at h
  dsimp only at h
  split <;> rename_i hp
  · rw [ite_eq_left hp] at h
    have ha : -5 ≤ (horizontal n : ℝ) := by exact_mod_cast h.1
    have hc : 5 * |(vertical n : ℝ)| ≤ 2 * (15 - (horizontal n : ℝ)) := by exact_mod_cast h.2
    have hd : (horizontal n : ℝ) ≤ 15 := by linarith [abs_nonneg (vertical n : ℝ)]
    have hg := mul_le_mul_of_nonneg_right hc (abs_nonneg z.im)
    rcases le_total (15 * z.re) (-5 * z.re - 8 * |z.im|) with hu | hu
    · exact (min_le_left _ _).trans (by
        nlinarith only [hg, mul_le_mul_of_nonneg_right hu
          (sub_nonneg.mpr hd)])
    · exact (min_le_right _ _).trans (by
        nlinarith only [hg, mul_le_mul_of_nonneg_right hu
          (sub_nonneg.mpr ha)])
  · rw [ite_eq_right hp] at h
    have ha : (horizontal n : ℝ) ≤ 5 := by exact_mod_cast h.1
    have hc : 7 * |(vertical n : ℝ)| ≤ 5 * ((horizontal n : ℝ) + 9) := by exact_mod_cast h.2
    have hd : -9 ≤ (horizontal n : ℝ) := by linarith [abs_nonneg (vertical n : ℝ)]
    have hg := mul_le_mul_of_nonneg_right hc (abs_nonneg z.im)
    rcases le_total (-9 * z.re) (5 * z.re - 10 * |z.im|) with hu | hu
    · exact (min_le_left _ _).trans (by
        nlinarith only [hg, mul_le_mul_of_nonneg_right hu
          (sub_nonneg.mpr hd)])
    · exact (min_le_right _ _).trans (by
        nlinarith only [hg, mul_le_mul_of_nonneg_right hu
          (sub_nonneg.mpr ha)])

/-- Every vertex is the amplitude of an actual normalized character. -/
theorem support_attained (k : ℕ) (z : ℂ) :
    ∃ r : Fin 5 → Fin 4, (∑ i, normalized r i) % 2 = k % 2 ∧
      (amplitude (normalized r) * z).re = support k z := by
  have witness (r : Fin 5 → Fin 4) (x y : ℤ) (p : ℕ)
      (h : (∑ i, normalized r i) % 2 = p ∧ horizontal (normalized r) = x ∧
        vertical (normalized r) = y) (hp : k % 2 = p)
      (he : (x : ℝ) * z.re - (y : ℝ) * z.im = support k z) :
      ∃ r : Fin 5 → Fin 4, (∑ i, normalized r i) % 2 = k % 2 ∧
        (amplitude (normalized r) * z).re = support k z := by
    refine ⟨r, h.1.trans hp.symm, ?_⟩
    rw [Complex.mul_re, (amplitude_coordinates _).1, (amplitude_coordinates _).2,
      h.2.1, h.2.2, he]
  by_cases hp : k % 2 = 0
  · rcases le_total (15 * z.re) (-5 * z.re - 8 * |z.im|) with h | h
    · apply witness ![0, 0, 0, 0, 0] 15 0 0 (by decide +kernel) hp
      norm_num [support, hp, min_eq_left h]
      linarith
    rcases le_total 0 z.im with hs | hs
    · apply witness ![0, 0, 0, 3, 3] (-5) 8 0 (by decide +kernel) hp
      rw [support, ite_eq_left hp, min_eq_right h, abs_of_nonneg hs]
      norm_num
    · apply witness ![0, 0, 0, 1, 1] (-5) (-8) 0 (by decide +kernel) hp
      rw [support, ite_eq_left hp, min_eq_right h, abs_of_nonpos hs]
      norm_num
  · have ho : k % 2 = 1 := by omega
    rcases le_total (-9 * z.re) (5 * z.re - 10 * |z.im|) with h | h
    · apply witness ![0, 0, 1, 1, 1] (-9) 0 1 (by decide +kernel) ho
      norm_num [support, hp, min_eq_left h]
      linarith
    rcases le_total 0 z.im with hs | hs
    · apply witness ![0, 0, 0, 0, 3] 5 10 1 (by decide +kernel) ho
      rw [support, ite_eq_right hp, min_eq_right h, abs_of_nonneg hs]
      norm_num
    · apply witness ![0, 0, 0, 0, 1] 5 (-10) 1 (by decide +kernel) ho
      rw [support, ite_eq_right hp, min_eq_right h, abs_of_nonpos hs]
      norm_num

end TDCSG.Physics.ActionReadout.Square.Census.Boundary
