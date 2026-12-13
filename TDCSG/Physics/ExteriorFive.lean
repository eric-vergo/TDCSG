/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ExteriorCuts
public import TDCSG.Physics.Rhomb

/-!
# Fivefold exterior walks

At side length `2 ‖1 - ζ‖`, with the first ray along `1 - ζ`, every path using
the ten oriented rhomb directions is programmable. No matching rules are needed.
-/

@[expose] public section

namespace TDCSG.Exterior

open Five.Rhomb

/-- A side in the direction obtained by turning through `i` multiples of `π / 5`. -/
noncomputable def edge (i : ℕ) := 2 * (1 - zeta 5) * turn ^ i

theorem norm_edge (i : ℕ) : ‖edge i‖ = 2 * ‖1 - zeta 5‖ := by
  have ht : ‖turn‖ = 1 := by simp [turn, norm_pow, Five.norm_zeta]
  simp [edge, norm_pow, ht]

theorem edge_difference (k : ℕ) :
    ∃ i j : ℕ, edge k = 2 * (zeta 5 ^ i - zeta 5 ^ j) := by
  have ht : turn = (-1 : ℂ) * zeta 5 ^ 3 := by
    have hz : zeta 5 = Five.zeta := by simp [zeta, Letter.factor, Five.zeta]
    rw [turn, hz, neg_one_mul]
  rw [edge, ht, mul_pow, ← pow_mul]
  rcases neg_one_pow_eq_or ℂ k with h | h
  · exact ⟨3*k, 3*k+1, by rw [h, pow_succ]; ring⟩
  · exact ⟨3*k+1, 3*k, by rw [h, pow_succ]; ring⟩

theorem program_five {p : ℕ → ℂ} (hp : p 0 = -1)
    (h : ∀ k, ∃ d, p (k + 1) = p k + edge d) : ∃ W, Programs 5 p W := by
  apply program (by decide) hp
  intro k
  obtain ⟨d, hd⟩ := h k
  obtain ⟨i, j, he⟩ := edge_difference d
  exact ⟨i, j, by rw [hd, he]⟩

/-- Applies in particular to any unbounded edge walk in a Penrose rhomb tiling
placed at this scale and orientation, starting at the left centre. -/
theorem five_cuts {r : ℝ} (hr : 0 < r) {p : ℕ → ℂ} (hp : p 0 = -1)
    (h : ∀ k, ∃ d, p (k + 1) = p k + edge d) (hu : ∀ B : ℝ, ∃ k, B < ‖p k‖) :
    ∃ W, Programs 5 p W ∧ (Cuts 5 r W).Infinite := by
  obtain ⟨W, hw⟩ := program_five hp h
  exact ⟨W, hw, unbounded_cuts (by decide) hr hw hu⟩

end TDCSG.Exterior

end
