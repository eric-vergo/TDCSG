/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.Orbit

/-!
# Sharpness of the order bound for exterior orbits

At order two the fixed right test circle breaks an unrestricted orbit into
distinct physical orbits even among mobile points.
-/

@[expose] public section

open Complex

namespace TDCSG.Exterior

private theorem glob_half (l : Letter) (z : ℂ) : l.glob 2 z = 2 * l.center - z := by
  have h : l.factor 2 = -1 := by
    have ha : 2 * (Real.pi : ℂ) * I / (2 : ℕ) = Real.pi * I := by push_cast; ring
    cases l <;> simp only [Letter.factor, ha, exp_neg, exp_pi_mul_I, inv_neg, inv_one]
  rw [Letter.glob, h]
  ring

private def rayPair (x z : ℂ) : Prop :=
  ∃ k : ℕ, z = x + 4 * k ∨ z = -2 - x - 4 * k

private theorem rayPair_run {r : ℝ} {x z : ℂ} (hx : dist x 1 = r) (w : List Letter)
    (hz : rayPair x z) : rayPair x (run 2 r w z) := by
  induction w generalizing z with
  | nil => exact hz
  | cons l w ih =>
    rw [run]
    apply ih
    rw [step]
    split
    · rename_i h
      rw [glob_half]
      have hc : l.center = -1 ∨ l.center = 1 := by
        cases l <;> first | exact .inl rfl | exact .inr rfl
      obtain ⟨k, hk⟩ := hz
      rcases hc with hl | hl
      · rw [hl]
        rcases hk with rfl | rfl
        · exact ⟨k, .inr (by ring)⟩
        · exact ⟨k, .inl (by ring)⟩
      · rw [hl] at h ⊢
        rcases hk with rfl | rfl
        · cases k with
          | zero => simp [hx] at h
          | succ k => exact ⟨k, .inr (by push_cast; ring)⟩
        · exact ⟨k + 1, .inl (by push_cast; ring)⟩
    · exact hz

/-- For every positive radius, the unrestricted right half-turn relates two
mobile points which belong to distinct physical orbits. -/
theorem halfTurn_counterexample {r : ℝ} (hr : 0 < r) :
    Mobile r (1 + r * I) ∧ Mobile r (1 - r * I) ∧
      globalWord 2 [.b] (1 + r * I) = 1 - r * I ∧
      1 - r * I ∉ Set.range (fun w ↦ run 2 r w (1 + r * I)) := by
  refine ⟨.inl ?_, .inl ?_, ?_, ?_⟩
  · rw [dist_eq_norm]
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    simp [Complex.sq_norm, normSq_apply]
    nlinarith
  · rw [dist_eq_norm]
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    simp [Complex.sq_norm, normSq_apply]
    nlinarith
  · rw [globalWord, globalWord, glob_half, Letter.center, rightCenter]
    ring
  · rintro ⟨w, hw⟩
    have hx : dist (1 + r * I) 1 = r := by simp [dist_eq_norm, abs_of_pos hr]
    have h := rayPair_run hx w (z := 1 + r * I) ⟨0, .inl (by simp)⟩
    change run 2 r w (1 + r * I) = 1 - r * I at hw
    rw [hw] at h
    obtain ⟨k, hk | hk⟩ := h
    · have hi := congrArg im hk
      simp at hi
      linarith
    · have hre := congrArg re hk
      simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]

end TDCSG.Exterior

end
