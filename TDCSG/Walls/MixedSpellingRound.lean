/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MixedSpellingGrid

/-!
# Lattice rounding by active translations

Reducing a largest coefficient of magnitude at least one never increases the distance
to the chosen origin. The same argument handles arbitrary inputs and integer cleanup.
-/

@[expose] public noncomputable section

open Complex Metric TDCSG.Physics.SpinMask TDCSG.Supercritical
open scoped Real ComplexConjugate

namespace TDCSG.Walls.MixedSpelling

variable {m n : ℕ} {s : ℝ} {x y : ℂ} {u w : Word}

namespace Grid

variable (G : Grid m n)

private theorem direction {a b : ℝ} (ha : 1 ≤ |a|) (hb : |b| ≤ |a|) :
    ∃ i : ℤ, (i = 1 ∨ i = -1) ∧ |a + i| + 1 = |a| ∧
      (a + i) ^ 2 + 2 * (a + i) * b * G.h.re ≤ a ^ 2 + 2 * a * b * G.h.re := by
  have h : |b * G.h.re| ≤ |a| * (1 / 2) := by
    rw [abs_mul]
    exact mul_le_mul hb G.angle (abs_nonneg _) (abs_nonneg _)
  rcases le_total 0 a with he | he
  · rw [abs_of_nonneg he] at ha h ⊢
    refine ⟨-1, Or.inr rfl, ?_, ?_⟩ <;> push_cast
    · rw [abs_of_nonneg (by linarith : 0 ≤ a + -1)]
      ring
    linarith [(abs_le.mp h).1]
  rw [abs_of_nonpos he] at ha h ⊢
  refine ⟨1, Or.inl rfl, ?_, ?_⟩ <;> push_cast
  · rw [abs_of_nonpos (by linarith : a + 1 ≤ 0)]
    ring
  linarith [(abs_le.mp h).2]

private theorem step {a b : ℝ} (h : ¬ (|a| < 1 ∧ |b| < 1)) :
    ∃ i j : ℤ, |a + i| + |b + j| + 1 = |a| + |b| ∧
      ‖G.vec (a + i) (b + j)‖ ≤ ‖G.vec a b‖ ∧
      Move m n (G.vec (a + i) (b + j) - G.vec a b) := by
  rcases le_total |b| |a| with hle | hle
  · obtain ⟨i, hi, he, hd⟩ := G.direction (show 1 ≤ |a| by
      by_contra! ht; exact h ⟨ht, hle.trans_lt ht⟩) hle
    refine ⟨i, 0, ?_⟩
    rw [Int.cast_zero, add_zero]
    refine ⟨by linarith, ?_, ?_⟩
    · apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [G.vec_sq, G.vec_sq]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    rcases hi with rfl | rfl
    · rw [show G.vec (a + (1 : ℤ)) b - G.vec a b = G.e by unfold vec; push_cast; ring]
      exact G.first
    rw [show G.vec (a + (-1 : ℤ)) b - G.vec a b = -G.e by unfold vec; push_cast; ring]
    exact G.first.neg
  obtain ⟨i, hi, he, hd⟩ := G.direction (show 1 ≤ |b| by
    by_contra! ht; exact h ⟨hle.trans_lt ht, ht⟩) hle
  refine ⟨0, i, ?_⟩
  rw [Int.cast_zero, add_zero]
  refine ⟨by linarith, ?_, ?_⟩
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [G.vec_sq, G.vec_sq]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  rcases hi with rfl | rfl
  · rw [show G.vec a (b + (1 : ℤ)) - G.vec a b = G.e * G.h by unfold vec; push_cast; ring]
    exact G.second
  rw [show G.vec a (b + (-1 : ℤ)) - G.vec a b = -(G.e * G.h) by unfold vec; push_cast; ring]
  exact G.second.neg

/-- Reduce about any origin whose entire required ball fits in the safe region. -/
theorem reduce (hs : 25 ≤ s) (o : ℂ) (a b : ℝ) (hx : ‖o‖ + ‖G.vec a b‖ ≤ 19) :
    ∃ i j : ℤ, |a + i| < 1 ∧ |b + j| < 1 ∧
      Spells m n s (o + G.vec a b) (o + G.vec (a + i) (b + j)) 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (|a| + |b|)
  induction N generalizing a b with
  | zero => norm_num at hN; linarith [abs_nonneg a, abs_nonneg b]
  | succ N ih =>
    by_cases h : |a| < 1 ∧ |b| < 1
    · exact ⟨0, 0, by simpa using h.1, by simpa using h.2, by simpa using
        (Spells.refl (m := m) (n := n) (s := s) (o + G.vec a b))⟩
    obtain ⟨i, j, he, hd, hm⟩ := G.step h
    push_cast at hN
    obtain ⟨k, l, hk, hl, hw⟩ := ih (a + i) (b + j) (by linarith) (by linarith)
    have ht : Spells m n s (o + G.vec a b) (o + G.vec (a + i) (b + j)) 0 := by
      have eq : o + G.vec a b + (G.vec (a + i) (b + j) - G.vec a b) =
          o + G.vec (a + i) (b + j) := by ring
      rw [← eq]
      refine hm.spells hs ((norm_add_le _ _).trans hx) ?_
      rw [eq]
      exact (norm_add_le _ _).trans (by linarith)
    refine ⟨i + k, j + l, ?_⟩
    simpa only [Int.cast_add, ← add_assoc, add_zero] using And.intro hk ⟨hl, ht.trans hw⟩

private theorem cast_small {i : ℤ} (h : |(i : ℝ)| < 1) : (i : ℝ) = 0 := by
  have h' : |i| < 1 := by exact_mod_cast h
  obtain ⟨h₁, h₂⟩ := abs_lt.mp h'
  exact_mod_cast (show i = 0 by omega)

/-- Remove the entire integer error, even when two coefficients tie in magnitude. -/
theorem cleanup (hs : 25 ≤ s) {d : ℂ} (hd : G.Integral d) (hx : ‖x‖ + ‖d‖ ≤ 19) :
    Spells m n s (x + d) x 0 := by
  obtain ⟨i, j, rfl⟩ := hd
  obtain ⟨k, l, hk, hl, hw⟩ := G.reduce hs x i j hx
  rw [← Int.cast_add] at hk
  rw [← Int.cast_add] at hl
  rw [← Int.cast_add, ← Int.cast_add, cast_small hk, cast_small hl] at hw
  simpa [vec] using hw

/-- Translate into the core while retaining a certificate of the lattice error. -/
theorem round (hs : 25 ≤ s) (hx : ‖x‖ ≤ 19) :
    ∃ d, G.Integral d ∧ ‖x + d‖ ≤ 11 ∧ Spells m n s x (x + d) 0 := by
  obtain ⟨a, b, rfl⟩ := G.coords x
  obtain ⟨i, j, hi, hj, hw⟩ := G.reduce hs 0 a b (by simpa using hx)
  refine ⟨G.vec i j, ⟨i, j, rfl⟩, ?_⟩
  rw [show G.vec a b + G.vec i j = G.vec (a + i) (b + j) by unfold vec; push_cast; ring]
  exact ⟨G.small hi hj, by simpa using hw⟩

end Grid

end TDCSG.Walls.MixedSpelling
