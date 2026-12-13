/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.TangentWords

/-!
# A four-turn translation with a free center
-/

@[expose] public section

open scoped ComplexConjugate

namespace TDCSG.Continuation.Tangent

noncomputable section

/-- Position after the first pair of conjugated turns. -/
def mid (u x : ℂ) : ℂ := x + (conj b - 1) * (u - q ^ 3)

theorem pair (u v x : ℂ) :
    turn (conj b) v (turn b u x) = x + (conj b - 1) * (u - v) := by
  have h := undo_turn norm_b u x
  unfold turn at *
  linear_combination h

theorem third (u x : ℂ) : turn b q (mid u x) = turn b u (shift x) := by
  have h : b * conj b = 1 := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold turn mid shift
  linear_combination (u - q) * h

/-- The eight tests cover every left spin and every right turn. -/
def Fits (s : ℝ) (u : ℂ) : Prop :=
  ‖seed - u‖ < s ∧ ‖turn b u seed‖ < s ∧
  ‖turn b u seed - q ^ 3‖ < s ∧ ‖mid u seed‖ < s ∧
  ‖mid u seed - q‖ < s ∧ ‖turn b u (shift seed)‖ < s ∧
  ‖shift seed - u‖ < s ∧ ‖shift seed‖ < s

theorem open_fits (s : ℝ) : IsOpen {u | Fits s u} := by
  unfold Fits
  simp only [Set.ofPred_and]
  unfold turn mid
  repeat' first | apply IsOpen.inter | apply isOpen_lt <;> fun_prop

theorem path {s : ℝ} {u : ℂ} (hu : ∃ k : ℤ, u = q ^ k) (hx : ‖seed‖ < s)
    (hf : Fits s u) : Realizes s seed shift := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hf
  have H₁ : Realizes s seed (turn b u) := realize_turn .c rfl hu hx h₀ h₁
  have H₂ : Realizes s (turn b u seed) (turn (conj b) (q ^ 3)) := by
    apply realize_turn .cInv rfl ⟨3, rfl⟩ h₁ h₂
    change ‖turn (conj b) _ _‖ < s
    rw [pair]
    exact h₃
  have H₃ : Realizes s (mid u seed) (turn b q) := by
    apply realize_turn .c rfl ⟨1, (zpow_one q).symm⟩ h₃ h₄
    change ‖turn b _ _‖ < s
    rwa [third]
  have H₄ : Realizes s (turn b u (shift seed)) (turn (conj b) u) := by
    apply realize_turn .cInv rfl hu h₅
    · simpa [turn] using h₆
    · change ‖turn (conj b) _ _‖ < s
      rwa [undo_turn norm_b]
  have h₁₂ : Realizes s seed (mid u) := by
    rw [show mid u = turn (conj b) (q ^ 3) ∘ turn b u by funext x; exact (pair u _ x).symm]
    exact H₁.comp H₂
  rw [← third] at H₄
  rw [show shift = turn (conj b) u ∘ turn b q ∘ mid u by
    funext x
    simp only [Function.comp_apply, third, undo_turn norm_b]]
  exact h₁₂.comp (H₃.comp H₄)

theorem norm_seed : ‖seed‖ = 1 / 10 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  norm_num [seed]

private theorem cube : q ^ 3 = (⟨-61605999 / 64481201, 19040120 / 64481201⟩ : ℂ) := by
  apply Complex.ext <;> norm_num [q, pow_succ]

private theorem last (u x : ℂ) :
    turn b u (shift x) = turn b u x + (1 - b) * (q - q ^ 3) := by
  have h : b * conj b = 1 := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold turn shift
  linear_combination (q - q ^ 3) * h

private theorem checks :
    ‖turn b (-1) seed‖ < 9 / 10 ∧
    ‖turn b (-1) seed - q ^ 3‖ < 9 / 10 ∧ ‖mid (-1) seed‖ < 9 / 10 ∧
    ‖mid (-1) seed - q‖ < 9 / 10 ∧ ‖turn b (-1) (shift seed)‖ < 9 / 10 ∧
    ‖shift seed - -1‖ < 9 / 10 ∧ ‖shift seed‖ < 9 / 10 ∧
    1 / 10 < ‖shift seed‖ := by
  have hl : 141 / 100 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hu : Real.sqrt 2 < 142 / 100 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [last]
  simp only [turn, shift, mid, cube]
  repeat' constructor
  all_goals
    rw [← sq_lt_sq₀ (by positivity) (by positivity), Complex.sq_norm, Complex.normSq_apply]
    norm_num [q, seed, b]
    ring_nf
    linarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem shift_outside : 1 / 10 < ‖shift seed‖ := checks.2.2.2.2.2.2.2

theorem trial {s : ℝ} (hs : 9 / 10 < s) : Fits s (-1) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, _⟩ := checks
  refine ⟨?_, h₁.trans hs, h₂.trans hs, h₃.trans hs, h₄.trans hs, h₅.trans hs,
    h₆.trans hs, h₇.trans hs⟩
  suffices ‖seed - -1‖ = 9 / 10 by rwa [this]
  rw [Complex.norm_def, Complex.normSq_apply,
    Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  norm_num [seed]

end
end TDCSG.Continuation.Tangent

end
