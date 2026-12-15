/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Independent checks for the phase table and arithmetic word margins -/

open Equiv Metric Set TDCSG.Physics.SpinSection TDCSG.CriticalRadius
open TDCSG.CriticalRadius.WordMargin TDCSG.CriticalRadius.ProjectionHeight

namespace TDCSG.PhaseMarginReview

/-- Both generator tests, with no assumptions on the chosen site phases or positions. -/
def accepts {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Set (Turn ι))
    (d : ι → ℂˣ) (p : Perm ι) (s : ι → ℂˣ) : Prop :=
  (∀ i j, phaseTwist d p s i / phaseTwist d p s j ∈ phaseDefects T d) ∧
  (∀ i, (signature p, ∏ j, s j, phaseTwist d p s i) ∈ phaseTable T d)

/-- One full five-cycle is transitive. Even after normalization, the table accepts a
permutation that does not commute with the generator. -/
theorem cyclic_false_positive :
    ∃ a : Turn (Fin 5), a.p = finRotate 5 ∧ phaseDefects {a} 1 = phaseRatios {a} ∧
      ∃ p, accepts {a} 1 p 1 ∧ ¬ Reach {a} p 1 := by
  let a : Turn (Fin 5) :=
    ⟨finRotate 5, isCycle_finRotate_of_le (by decide), -1, by
      rw [support_finRotate_of_le (by decide), Finset.card_univ, Fintype.card_fin]
      exact (by decide : Odd 5).neg_one_pow⟩
  have hp : ∀ i, a.phase i = -1 := by
    intro i
    simp [a, Turn.phase, support_finRotate_of_le (by decide : 2 ≤ 5)]
  have hd : phaseDefects {a} 1 = phaseRatios {a} := by
    refine le_antisymm ?_ phaseRatios_le_phaseDefects
    rw [phaseDefects, Subgroup.closure_le]
    rintro _ ⟨b, hb, i, j, rfl⟩
    obtain rfl : b = a := hb
    simp [phaseTwist, hp]
  let p : Perm (Fin 5) := swap 0 1 * swap 1 2
  have hs : signature p = 1 := by
    dsimp only [p]
    rw [map_mul, signature_neg (Perm.sign_swap (by decide)),
      signature_neg (Perm.sign_swap (by decide)), neg_mul_neg, one_mul]
  refine ⟨a, rfl, hd, p, ⟨fun i j ↦ by simp [phaseTwist], fun i ↦ ?_⟩, ?_⟩
  · simp only [hs, phaseTwist, Pi.one_apply, mul_one, div_one, Finset.prod_const_one]
    exact (phaseTable {a} 1).one_mem
  · have aux {q s} (h : Reach {a} q s) : Commute q a.p := by
      induction h with
      | one => exact Commute.one_left _
      | @step b hb =>
        obtain rfl : b = a := hb
        exact Commute.refl _
      | mul _ _ h k => exact h.mul_left k
      | inv _ h => exact h.inv_left
    exact fun h ↦ (by decide +kernel : p * a.p ≠ a.p * p) (aux h).eq

/-- The four-site path has every permutation. With the trivial site phases even
a constant quarter-phase row passes. A proper even edge gives a correcting choice. -/
theorem path_false_positive :
    position path = ⊤ ∧ accepts path 1 1 (fun _ ↦ quarter) ∧
      ¬ Reach path 1 (fun _ ↦ quarter) ∧
      ∃ d, phaseDefects path d = phaseRatios path ∧ ¬ accepts path d 1 (fun _ ↦ quarter) := by
  let a := edge (2 : Fin 4) 3 (by decide)
  have ha : a ∈ path := .inl rfl
  have he : Even a.p.support.card := by rw [edge_card]; decide
  have hpos : position path = ⊤ := by
    rw [eq_top_iff]
    exact fun p _ ↦ (path_tree.positions path_nontrivial p).mpr (.inr ⟨a, ha, he⟩)
  have hno : ¬ Reach path 1 (fun _ ↦ quarter) := by
    intro h
    have hsq := ((path_tree.kernel path_nontrivial _).mp h).1 0
    rw [quarter_sq] at hsq
    exact (show (-1 : ℂ) ≠ 1 by norm_num) (congrArg Units.val hsq)
  obtain ⟨d, hd⟩ := exists_phaseDefects_eq_phaseRatios_of_proper_even hpos ha he (by decide)
  refine ⟨hpos, ⟨by simp, fun i ↦ ?_⟩, hno, d, hd,
    fun h ↦ hno ((reach_iff_phaseTable hpos hd).mpr h)⟩
  have hq : quarter ∈ phaseDefects path 1 := by
    have h₂ : 2 ∈ a.p.support := by decide
    have h₀ : 0 ∉ a.p.support := by decide
    apply Subgroup.subset_closure
    exact ⟨a, ha, 2, 0, by simp only [phaseTwist, Turn.phase, ite_eq_left h₂, ite_eq_right h₀,
      Pi.one_apply, mul_one, div_one]; rfl⟩
  have hprod : (∏ _ : Fin 4, quarter) = 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, show 4 = 2 * 2 by decide,
      pow_mul, quarter_sq, neg_one_sq]
  rw [map_one, hprod, phaseTwist_one]
  exact phaseTable_scalar_mem hq

/-- Totient two gives one common tolerance for all depths, even after a simultaneous
change in the seed and both radii. -/
theorem third_order (w : List Letter) :
    dist (word 3 3 (3 / 2) (3 / 2) w 0) (word 3 3 (49 / 32) (47 / 32) w (1 / 64)) = 1 / 64 ∧
    ∀ l : Letter, (dist (word 3 3 (3 / 2) (3 / 2) w 0) l.center ≤ 3 / 2 ↔
      dist (word 3 3 (49 / 32) (47 / 32) w (1 / 64)) l.center < side (49 / 32) (47 / 32) l) := by
  have hr : Radius (Nat.lcm 3 3) 9 4 (3 / 2) :=
    Radius.of_ratio (by norm_num) (by decide) (by decide) (by norm_num)
  have hd : dist (0 : ℂ) (1 / 64) = 1 / 64 := by
    norm_num [norm_div]
  rw [← hd]
  apply stable_common (L := w.length) (by decide) hr (.zero _) _ le_rfl
  rw [hd, gap, Nat.lcm_self, Nat.totient_prime (by decide : Nat.Prime 3)]
  norm_num

/-- At radius one the small-error condition holds at a rational point. Below that
radius the seed has only one image, so the required growth fails. -/
theorem small_error_without_growth :
    (∀ e : ℕ, ∀ C > (0 : ℝ), ∃ (L : ℕ) (t : ℝ), 0 ≤ t ∧ t < 1 ∧
      (orbit 7 7 t t 0).encard ≤ L ∧ C * (1 ^ 2 - t ^ 2) * (2 * L + 1 : ℝ) ^ e < 1) ∧
    ¬ ∀ k : ℕ, ∃ t < (1 : ℝ), k < (orbit 7 7 t t 0).encard := by
  have fixed (t : ℝ) (ht : t < 1) : (orbit 7 7 t t 0).encard ≤ ((1 : ℕ) : ℕ∞) := by
    have h : (0 : ℂ) ∉ diskUnion t t := by
      simp [diskUnion, leftDisk, rightDisk, leftCenter, rightCenter, ht.not_ge]
    have sub : orbit 7 7 t t 0 ⊆ {0} := by
      rintro z ⟨g, hg, rfl⟩
      exact apply_eq_of_notMem_diskUnion hg h
    simpa using encard_le_encard sub
  constructor
  · intro e C hC
    obtain ⟨δ, hδ, hδ'⟩ := exists_between
      (lt_min one_pos (show 0 < 1 / (2 * C * 3 ^ e) by positivity))
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hδ'
    have ht := sub_lt_self (1 : ℝ) hδ
    refine ⟨1, 1 - δ, sub_nonneg.mpr h₁.le, ht, fixed _ ht, ?_⟩
    rw [Nat.cast_one, mul_one, show (2 : ℝ) + 1 = 3 by norm_num]
    calc
      _ ≤ C * (2 * δ) * 3 ^ e := by
        gcongr
        nlinarith [sq_nonneg δ]
      _ = δ * (2 * C * 3 ^ e) := by ring
      _ < 1 := (lt_div_iff₀ (by positivity)).mp h₂
  · intro hg
    obtain ⟨t, ht, h⟩ := hg 1
    exact h.not_ge (fixed t ht)

local notation "B" => (1.623576155884372 : ℝ)

set_option maxRecDepth 4096 in
/-- Explicit witnesses for failure of the small-error condition at the certificate. -/
theorem seven_error (L : ℕ) (t : ℝ) (ht : 0 ≤ t) (hlt : t < B)
    (h : (orbit 7 7 t t 0).encard ≤ L) :
    1 ≤ 2 * 10 ^ 88 * (B ^ 2 - t ^ 2) * (2 * L + 1 : ℝ) ^ 4 := by
  have hδ : 1 / (2 * 10 ^ 88 * (L + 1 : ℝ) ^ 4) ≤ B - t := by
    by_contra! hsmall
    exact h.not_gt (seven_orbit (by
      rw [norm_zero, zero_add, max_self, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
      exact hsmall))
  have hgap : B - t ≤ B ^ 2 - t ^ 2 := by
    rw [sq_sub_sq, mul_comm]
    exact le_mul_of_one_le_right (sub_nonneg.mpr hlt.le) (by linarith)
  calc
    1 ≤ (B - t) * (2 * 10 ^ 88 * (L + 1 : ℝ) ^ 4) := (div_le_iff₀ (by positivity)).mp hδ
    _ = 2 * 10 ^ 88 * (B - t) * (L + 1 : ℝ) ^ 4 := by rw [mul_left_comm, ← mul_assoc]
    _ ≤ _ := by
      have hh := (sub_nonneg.mpr hlt.le).trans hgap
      gcongr
      linarith [Nat.cast_nonneg (α := ℝ) L]

#print axioms seven_error
#print axioms cyclic_false_positive
#print axioms path_false_positive
#print axioms third_order
#print axioms small_error_without_growth
#print axioms reach_iff_phaseTable
#print axioms exists_phaseDefects_eq_phaseRatios
#print axioms exists_phaseDefects_eq_phaseRatios_of_proper_even
#print axioms reach_one_iff_of_proper_turns
#print axioms Radius.of_ratio
#print axioms test_gap
#print axioms two_gap_le_dist
#print axioms stable
#print axioms wordCost_gap
#print axioms word_ne
#print axioms orbit_eq
#print axioms gap_le_move
#print axioms threshold_gap
#print axioms seven_gap
#print axioms seven_orbit
#print axioms seven_threshold

end TDCSG.PhaseMarginReview
