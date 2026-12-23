/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.CriticalRadius.CubicRankCritical
import TDCSG.CriticalRadius.CubicRankExample

/-!
# Checks on the sextic shift obstruction

Run with lake env lean scripts/critical-radius/CubicRank.lean.
-/

open Set Submodule TDCSG TDCSG.Supercritical TDCSG.CriticalRadius
open TDCSG.CriticalRadius.Sturmian
open CubicRank QuarticTracks

namespace CubicRankChecks

theorem orders {n : ℕ} (hn : n ∈ ({7, 9, 14, 18} : Finset ℕ)) :
    3 ≤ n ∧ n.totient = 6 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl <;> decide

theorem pairs_at_sextic_orders {n : ℕ} (hn : n ∈ ({7, 9, 14, 18} : Finset ℕ))
    {S : Set ℂ} (hS : ∀ z ∈ S, ∃ B, CyclotomicSize n B z) {a : ℝ}
    (ha : Irrational a) (hK : (a : ℂ) ∈ cyclotomicField n) :
    Pairs S a ↔ Line n (span ℚ S) :=
  pairs_iff_line (orders hn).1 (orders hn).2 hS ha hK

theorem critical_sextic_orders {n : ℕ} (hn : n ∈ ({7, 9, 14, 18} : Finset ℕ)) :
    IsAlgebraic ℚ (firstRadius n n) ∨ Placement n ∨
      ∀ p : ℂ, (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite →
        ∃ δ₀ > (0 : ℝ),
          (∀ δ ∈ Ioc 0 δ₀, let S := shifts n n (criticalRadius n) p δ
            Module.finrank ℚ (span ℚ S) = 4 ∧ ¬ Line n (span ℚ S)) ∧
          ∀ a : ℝ, Irrational a →
            ∃ ε > (0 : ℝ), ∀ δ ≤ δ₀,
              ∀ x ∈ span ℤ (shifts n n (criticalRadius n) p δ), x ≠ 0 →
                a • x ∈ span ℤ (shifts n n (criticalRadius n) p δ) → ε ≤ ‖x‖ := by
  rcases firstRadius_trichotomy (orders hn).1 (orders hn).2 with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  right
  right
  intro p hp
  obtain ⟨δ₀, hδ₀, hr, hg⟩ := h p hp
  refine ⟨δ₀, hδ₀, hr, ?_⟩
  intro a ha
  obtain ⟨ε, hε, hg⟩ := hg a ha
  refine ⟨ε, hε, fun δ hδ x hx hx₀ hax ↦ ?_⟩
  have hle : shifts n n (criticalRadius n) p δ ⊆ shifts n n (criticalRadius n) p δ₀ :=
    fun _ hy ↦ ⟨hy.1.trans hδ, hy.2⟩
  exact hg x (span_mono hle hx) hx₀ (span_mono hle hax)

theorem rational_pair_at_seven (ht : ¬ IsAlgebraic ℚ (criticalRadius 7))
    {p : ℂ} (hp : (orbit 7 7 (criticalRadius 7) (criticalRadius 7) p).Infinite)
    {δ : ℝ} (hδ : 0 < δ) {a : ℝ} (ha : Irrational a) (haK : (a : ℂ) ∈ cyclotomicField 7) :
    ∃ x ∈ span ℚ (shifts 7 7 (criticalRadius 7) p δ), x ≠ 0 ∧
      a • x ∈ span ℚ (shifts 7 7 (criticalRadius 7) p δ) :=
  exists_pair_at_critical (by decide) (by decide) ht hp hδ ha haK

theorem dense_gap_at_seven :
    ∃ S : Finset ℂ, Module.finrank ℚ (span ℚ (S : Set ℂ)) = 4 ∧
      Dense (span ℤ (S : Set ℂ) : Set ℂ) ∧
      ∀ a : ℝ, Irrational a → Gap (S : Set ℂ) a := by
  obtain ⟨S, hS, hd, hdense, hn⟩ := exists_dense_rank_four (N := 7) (by decide) (by decide)
  refine ⟨S, hd, hdense, fun a ha ↦ ?_⟩
  by_cases hk : (a : ℂ) ∈ cyclotomicField 7
  · exact (gap_iff_not_line (by decide) (by decide) hS ha hk).mpr hn
  · exact gap_of_not_mem_field hS hk

#print axioms CubicRank.finrank_realField
#print axioms CubicRank.realField_eq_span
#print axioms CubicRank.hasTriple_iff_line
#print axioms CubicRank.exists_pair_of_rank
#print axioms CubicRank.pairs_iff_line
#print axioms CubicRank.Pairs.of_irrational
#print axioms CubicRank.gap_iff_not_line
#print axioms CubicRank.gap_of_not_mem_field
#print axioms CubicRank.line_or_rank
#print axioms CubicRank.exists_pair_at_critical
#print axioms CubicRank.firstRadius_trichotomy
#print axioms CubicRank.exists_dense_rank_four
#print axioms pairs_at_sextic_orders
#print axioms critical_sextic_orders
#print axioms rational_pair_at_seven
#print axioms dense_gap_at_seven

end CubicRankChecks
