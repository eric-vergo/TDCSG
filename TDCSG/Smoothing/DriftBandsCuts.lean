/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.DriftBandsTransfer

/-!
# All possible gate events through forty nominal ticks
-/

@[expose] public section

namespace TDCSG.Smoothing.DriftBands

variable {δ ε : ℝ} {L p : ℕ}

/-- Comparisons for both gates. Each becomes relevant once its two tick labels fit
in the observation window. -/
def Matches (δ ε : ℝ) (L : ℕ) : Prop :=
  (4 < L → (δ < 0 ↔ ε < 0) ∧ (0 < δ ↔ 0 < ε)) ∧
  (11 < L → (δ ≤ -24 / 275 ↔ ε ≤ -24 / 275)) ∧
  (19 < L → (δ ≤ -24 / 475 ↔ ε ≤ -24 / 475)) ∧
  (27 < L → (δ ≤ -8 / 225 ↔ ε ≤ -8 / 225)) ∧
  (35 < L → (δ ≤ -24 / 875 ↔ ε ≤ -24 / 875)) ∧
  (13 < L → (24 / 325 ≤ δ ↔ 24 / 325 ≤ ε)) ∧
  (21 < L → (8 / 175 ≤ δ ↔ 8 / 175 ≤ ε)) ∧
  (29 < L → (24 / 725 ≤ δ ↔ 24 / 725 ≤ ε)) ∧
  (37 < L → (24 / 925 ≤ δ ↔ 24 / 925 ≤ ε)) ∧
  (37 < L → (δ ≤ 88 / 925 ↔ ε ≤ 88 / 925)) ∧
  (39 < L → (-88 / 975 ≤ δ ↔ -88 / 975 ≤ ε))

set_option maxHeartbeats 600000 in
-- Enumerate all integer gaps and offsets for the two gates.
private theorem casesCut {d k p m : ℤ} (hp : p = 4 ∨ p = 8) (hd : |d| < 40)
    (h : 80 * |m| ≤ 25 * |d|) (hm : m = p * (25 * k + 9) - 25 * d) :
    (d = 37 ∧ m = 11) ∨ (d = -39 ∧ m = 11) ∨
    ((d = 11 ∨ d = 19 ∨ d = 27 ∨ d = 35 ∨ d = -13 ∨ d = -21 ∨ d = -29 ∨ d = -37) ∧
      m = -3) := by
  rw [abs_lt] at hd
  simp only [abs_eq_max_neg] at h
  rcases hp with rfl|rfl <;> omega

private theorem away {d m : ℤ} (ha : 25 * |d| < 80 * |m|)
    (hδ : |δ| ≤ 1 / 10) (hε : |ε| ≤ 1 / 10) :
    (25 * d * δ ≤ 8 * (m : ℝ) ↔ 25 * d * ε ≤ 8 * (m : ℝ)) ∧
    (25 * d * δ < 8 * (m : ℝ) ↔ 25 * d * ε < 8 * (m : ℝ)) := by
  have small (x : ℝ) (hx : |x| ≤ 1 / 10) : |25 * d * x| < 8 * |(m : ℝ)| := by
    have a : 25 * |(d : ℝ)| < 80 * |(m : ℝ)| := by exact_mod_cast ha
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 25)]
    linarith [mul_le_mul_of_nonneg_left hx (abs_nonneg (d : ℝ))]
  have a := abs_lt.mp (small δ hδ)
  have b := abs_lt.mp (small ε hε)
  rcases le_total 0 (m : ℝ) with h|h
  · rw [abs_of_nonneg h] at a b
    exact ⟨iff_of_true a.2.le b.2.le, iff_of_true a.2 b.2⟩
  rw [abs_of_nonpos h] at a b
  constructor <;> constructor <;> intro <;> linarith

local macro "check_cut " h:ident : tactic => `(tactic|
  (refine Iff.trans ?_ (($h (by omega)).trans ?_) <;>
    norm_num <;> constructor <;> intro <;> linarith))

private theorem weak {d k m : ℤ} (hp : p = 4 ∨ p = 8) (hL : L ≤ 40) (hd : |d| < L)
    (hm : m = p * (25 * k + 9) - 25 * d) (hδ : |δ| ≤ 1 / 10) (hε : |ε| ≤ 1 / 10)
    (h : Matches δ ε L) :
    25 * d * δ ≤ 8 * (m : ℝ) ↔ 25 * d * ε ≤ 8 * (m : ℝ) := by
  by_cases ha : 25 * |d| < 80 * |m|
  · exact (away ha hδ hε).1
  obtain ⟨_, a, b, c, e, f, g, i, j, r, s⟩ := h
  have ht := abs_lt.mp hd
  rcases casesCut (by exact_mod_cast hp) (by omega) (le_of_not_gt ha) hm with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h, rfl⟩
  · check_cut r
  · check_cut s
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · check_cut a
  · check_cut b
  · check_cut c
  · check_cut e
  · check_cut f
  · check_cut g
  · check_cut i
  check_cut j

private theorem strict {d k m : ℤ} (hp : p = 4 ∨ p = 8) (hL : L ≤ 40) (hd : |d| < L)
    (hm : m = p * (25 * k) - 25 * d) (hδ : |δ| ≤ 1 / 10) (hε : |ε| ≤ 1 / 10)
    (h : Matches δ ε L) :
    25 * d * δ < 8 * (m : ℝ) ↔ 25 * d * ε < 8 * (m : ℝ) := by
  by_cases ha : 25 * |d| < 80 * |m|
  · exact (away ha hδ hε).2
  rw [show m = 25 * (p * k - d) by rw [hm]; ring] at ha
  simp only [abs_eq_max_neg] at ha hd
  have hz : (p : ℤ) * k - d = 0 := by omega
  by_cases h₀ : d = 0
  · simp [h₀]
  have q : 4 < L := by rcases hp with rfl|rfl <;> norm_num at hz <;> omega
  rw [show m = 0 by linear_combination hm + 25 * hz, Int.cast_zero, mul_zero,
    mul_neg_iff (a := 25 * (d : ℝ)) (b := δ), mul_neg_iff (a := 25 * (d : ℝ)) (b := ε)]
  exact or_congr (and_congr Iff.rfl (h.1 q).1) (and_congr Iff.rfl (h.1 q).2)

/-- The integer event list suffices for the full finite-word comparison. -/
theorem Matches.sameCuts (h : Matches δ ε L) (hp : p = 4 ∨ p = 8) (hL : L ≤ 40)
    (hδ : |δ| ≤ 1 / 10) (hε : |ε| ≤ 1 / 10) : SameCuts δ ε L p := by
  intro d k hd
  have a := weak (k := k) hp hL hd rfl hδ hε h
  have b := strict (k := k) hp hL hd rfl hδ hε h
  push_cast at a b
  exact ⟨a, b⟩

end TDCSG.Smoothing.DriftBands
