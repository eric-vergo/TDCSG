/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! Independent controls for the repeated rational fibre and sextic shift spans. -/

open Set Submodule TDCSG TDCSG.CriticalRadius TDCSG.CriticalRadius.Sturmian
open TDCSG.Physics TDCSG.Physics.RepeatFibre TDCSG.Physics.MixtureRecovery
open TDCSG.Physics.Tetrahedron (Colour)
open TDCSG.Physics.TorsionSigned TDCSG.Physics.SingleRepeat

namespace FibreCubicReview

/-- A signed primitive progression at the reference direction can have negative bases. -/
theorem negative_reference_control :
    Solution 2 3 (-1) (-1) (-1) 1 ∧ ¬ PrimitiveNontrivial (-1) (-1) (-1) := by
  norm_num [Solution, PrimitiveNontrivial]

/-- Opposite nonzero inputs force the excluded zero base in either residual system. -/
theorem opposite_bases_excluded {x z : ℤ} {B : ℕ} :
    ¬ Solution 2 3 x (-x) z B ∧ ¬ Solution 4374 1 x (-x) z B := by
  constructor <;> intro h <;> obtain ⟨_, _, hz, _, _, hs, _⟩ := h
  all_goals
    rw [(show Odd (17 : ℕ) by decide).neg_pow, add_neg_cancel] at hs
    exact hz (eq_zero_of_pow_eq_zero (by omega : z ^ 17 = 0))

/-- The absence of residual solutions characterizes graph recovery on the reference level. -/
theorem no_collision_iff_graph_recovery (H : Type*) [Fintype H] [Nonempty H] :
    ¬ Residual ↔
      ∀ w : Colour → ℚ, total w = 0 →
        (∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E],
          Fintype.card E ≤ 17 → ∀ g : E → V × V, gap g H w = gap g H reference) →
        SameWeights w reference := by
  rw [← graph_collision_iff_residual H]
  constructor
  · intro h w hw hg
    by_contra he
    exact h ⟨w, hw, he, hg⟩
  · rintro h ⟨w, hw, he, hg⟩
    exact he (h w hw hg)

/-- Swapping distinct entries produces a different labelled triple with the same graph gaps. -/
theorem permuted_reference_graph_tie (H : Type*) [Fintype H] [Nonempty H] :
    ∃ w : Colour → ℚ, w ≠ reference ∧ total w = 0 ∧
      (∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E],
        Fintype.card E ≤ 17 → ∀ g : E → V × V, gap g H w = gap g H reference) := by
  let σ : Equiv.Perm Colour := Equiv.swap .row .difference
  let w := reference ∘ σ
  obtain ⟨ht, he, hp⟩ := invariants_perm reference σ
  have hw : total w = 0 := ht.trans total_reference
  refine ⟨w, ?_, hw, (all_gaps_iff H w reference hw total_reference).mpr ?_⟩
  · intro h
    have hr := congrFun h Colour.row
    norm_num [w, σ, reference, weights] at hr
  · change invariant (reference ∘ σ) = invariant reference
    simp only [invariant, he, hp]

open CubicRank

/-- One dense rank-four span has rational pairs at every nonzero real field
slope, while every irrational slope has a positive gap for integral pairs. -/
theorem dense_rational_pairs_integral_gaps {N : ℕ} (hN : 3 ≤ N) (hd : N.totient = 6) :
    ∃ S : Finset ℂ, Module.finrank ℚ (span ℚ (S : Set ℂ)) = 4 ∧
      Dense (span ℤ (S : Set ℂ) : Set ℂ) ∧
      (∀ a : ℝ, a ≠ 0 → (a : ℂ) ∈ cyclotomicField N →
        ∃ x ∈ span ℚ (S : Set ℂ), x ≠ 0 ∧ a • x ∈ span ℚ (S : Set ℂ)) ∧
      ∀ a : ℝ, Irrational a → Gap (S : Set ℂ) a := by
  obtain ⟨S, hsize, hr, hdense, hn⟩ := exists_dense_rank_four hN hd
  have hS : ∀ x ∈ (S : Set ℂ), ∃ H, CyclotomicSize N H x := hsize
  have hK : span ℚ (S : Set ℂ) ≤ (cyclotomicField N).toSubmodule := by
    apply span_le.mpr
    intro x hx
    obtain ⟨_, ⟨z, rfl, _, _⟩⟩ := hS x hx
    exact z.2
  refine ⟨S, hr, hdense, ?_, ?_⟩
  · intro a ha haK
    exact exists_pair_of_rank (by omega) hd hK haK ha (by rw [hr])
  · intro a ha
    by_cases haK : (a : ℂ) ∈ cyclotomicField N
    · exact (gap_iff_not_line hN hd hS ha haK).mpr hn
    · exact gap_of_not_mem_field hS haK

/-- In a dense integer span, slope one has arbitrarily small nonzero integral pairs. -/
theorem pairs_one_of_dense {S : Set ℂ} (hS : Dense (span ℤ S : Set ℂ)) :
    Pairs S 1 := by
  intro ε hε
  obtain ⟨x, hx, hxd⟩ := hS.exists_dist_lt ((ε / 2 : ℝ) : ℂ) (half_pos hε)
  have hm : ‖((ε / 2 : ℝ) : ℂ)‖ = ε / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
  refine ⟨x, hx, ?_, ?_, by simpa using hx⟩
  · rintro rfl
    rw [dist_zero_right, hm] at hxd
    exact (lt_irrefl _ hxd)
  · have htri := dist_triangle x ((ε / 2 : ℝ) : ℂ) 0
    rw [dist_zero_right, dist_comm x, dist_zero_right, hm] at htri
    linarith

#print axioms negative_reference_control
#print axioms opposite_bases_excluded
#print axioms no_collision_iff_graph_recovery
#print axioms permuted_reference_graph_tie
#print axioms dense_rational_pairs_integral_gaps
#print axioms pairs_one_of_dense

end FibreCubicReview
