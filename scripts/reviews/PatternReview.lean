/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Independent checks of mechanical sampling and registered packet queries -/

open Set Metric TDCSG.CriticalRadius TDCSG.CriticalRadius.Sturmian TDCSG.Physics
open TDCSG.Suspension TDCSG.Supercritical TDCSG.Walls.OrbitRow TDCSG.Walls.StarModel
open TDCSG.Walls.AdaptiveRow TDCSG.Tiling.PatternSynthesis

namespace TDCSG.Tiling.PatternReview

open FactorLeak.Puncture

/-- At zero taps even the sole empty pattern violates the two-cut count. -/
theorem no_taps (a : ℝ) : (language a (fun _ : Fin 0 ↦ 0)).card = 1 := by
  classical
  apply Finset.card_eq_one.mpr
  refine ⟨fun _ ↦ false, ?_⟩
  ext w
  exact iff_of_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, fun j ↦ Fin.elim0 j⟩)
    (Finset.mem_singleton.mpr (funext fun j ↦ Fin.elim0 j))

/-- Sending the starts beyond any proposed transient rules out periodic tails. -/
theorem no_periodic_tail (p N : ℕ) (hp : 0 < p) :
    ¬ ∀ i, N ≤ i → Fibonacci.record 0 (i + p) = Fibonacci.record 0 i := by
  intro H
  obtain ⟨k, -, -, h⟩ := fivefold hp
  obtain ⟨s, hs, hread⟩ := h N
  let w := fun i ↦ Fibonacci.record 0 (N + i)
  have hw : Function.Periodic w p := fun i ↦ by
    simpa [w, Nat.add_assoc] using H (N + i) (Nat.le_add_right _ _)
  have ht : Reads p k (fun i ↦ s i - N) w := by
    intro i j
    simp only [w, ← Nat.add_assoc, Nat.add_sub_of_le (hs i), hread i j]
  have := ht.period_le_bound hw hp
  omega

/-- An unrestricted binary control attains the counting bound with a block of ones. -/
theorem block_cycle {m : ℕ} (hm : 0 < m) : ∃ (s : Fin (2 * m) → ℕ) (w : ℕ → Bool),
    Reads m 1 s w ∧ IsLeast {p : ℕ | 0 < p ∧ Function.Periodic w p} (2 * m) := by
  let w := fun n : ℕ ↦ decide (m ≤ n % (2 * m))
  have h : Reads m 1 (fun i ↦ 2 * m - i.val) w := by
    intro i j
    dsimp only [w]
    rw [mul_one, Bool.eq_iff_iff, decide_eq_true_eq, row_true]
    by_cases hj : j.val < i.val
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  refine ⟨_, _, h, ⟨by omega, fun n ↦ ?_⟩, fun p hp ↦ h.period_le_bound hp.2 hp.1⟩
  simp [w, Nat.add_mod_right]

/-- The mechanical improvement fails with just one tap. -/
theorem alternating_control :
    ∃ s, Reads 1 1 s (bit (1 / 2) 0) ∧ Function.Periodic (bit (1 / 2) 0) 2 := by
  refine ⟨Fin.val, ?_, fun n ↦ ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [bit, PatternSynthesis.row]
  · rw [Nat.add_comm, bit_shift, show (0 : ℝ) + ↑(2 : ℕ) * (1 / 2) = 1 by norm_num]
    simp only [bit, add_comm (1 : ℝ), Int.floor_add_one, add_sub_add_right_eq_sub, zero_add]

theorem nine_cycle : IsLeast {p : ℕ | 0 < p ∧ Function.Periodic (bit (slope 4) 0) p} 9 := by
  refine ⟨⟨by decide, periodic 4⟩, fun p hp ↦ ?_⟩
  exact (periodic_table (by decide : 0 < 4)).mechanical_period (by decide)
    (by norm_num [PatternSynthesis.slope]) hp.2 hp.1

/-- A singleton already breaks any list fixed before the erasure. -/
theorem hit_list (u : Fin 4 → ℂ) :
    ∃ E : Set ℂ, ¬ Five.RelativelyDense E ∧ ¬ Installed (necklaceRadius 5) E u :=
  ⟨{u 0}, not_relativelyDense_of_bounded Bornology.isBounded_singleton,
    fun h ↦ h.1 0 (mem_singleton _)⟩

/-- At the threshold, neither budget can compensate for reducing the other. -/
theorem budgets (v : ℂ) :
    let r := necklaceRadius 5
    Budget r 8 (width r 8) {v} 4 3 ∧ ¬ Budget r 8 (width r 8) {v} 3 8 ∧
      ¬ Budget r 8 (width r 8) {v} 8 2 := by
  simp only [budget_iff (le_refl _) (by decide : 2 ≤ 8)
    (not_relativelyDense_of_bounded Bornology.isBounded_singleton)]
  decide

/-- Sixteen returns on the plotted path cost eighty-nine letters. -/
theorem letters : (fiveChord.path (fiveChord.phase 0) 16).length = 89 := by
  have hx : (0 : ℝ) ∈ Ico 0 1 := by norm_num
  have hf : ⌊(16 : ℝ) * alpha⌋ = 9 := by
    rw [Int.floor_eq_iff, alpha_eq_sub_one]
    push_cast
    constructor <;> nlinarith [Real.one_lt_goldenRatio, Real.goldenRatio_sq]
  have h := fiveChord_path_length hx 16
  rw [clock_eq _ _ _ hx] at h
  norm_num [hf] at h
  exact_mod_cast h

/-- No additional phase can supply a ninth record at these four irregular taps. -/
theorem full (a : ℝ)
    (h : ∀ i : Fin 8, ∀ j, bit a 0 (SampleTable.start i + taps j) = SampleTable.row i j) :
    language a taps = Finset.univ.image SampleTable.row := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0 + SampleTable.start i * a, fun j ↦ ?_⟩
    rw [← bit_shift, h]
  · rw [Finset.card_image_of_injective _ (by decide : Function.Injective SampleTable.row),
      Finset.card_univ, Fintype.card_fin]
    exact card_language_le (by decide : 0 < 4) _ _

theorem plate_languages : language alpha taps = language (8 / 13) taps := by
  refine (full _ ?_).trans (full _ ?_).symm
  · intro i j
    rw [← SampleTable.row_eq, Bool.eq_iff_iff, Fibonacci.record_eq (by norm_num),
      Fibonacci.lower, bit, decide_eq_true_eq, Int.cast_natCast, Nat.cast_add_one]
  · exact fun i j ↦ SampleTable.rational_prefix_eq (SampleTable.time i j)

theorem plate_support (i : Fin 8) :
    (∃ b, column b (fun j ↦ Fibonacci.record 0 (SampleTable.start i + taps j)) ≠ 0) ↔
      i.val % 2 = 0 := by
  simp only [SampleTable.row_eq, SampleTable.column_support]

/-- Route the chronologically sampled bits into the very same installed tree. -/
theorem plate_tree (v : ℂ) :
    ∃ u : Fin 4 → ℂ, Installed (necklaceRadius 5) {v} u ∧
      ∃ t : Tree {v} 3, t.Uses u ∧ ∀ i : Fin 8,
        (∀ z ∈ closedBall (seed i) (width (necklaceRadius 5) 8),
          t.run (sample z 0 (necklaceRadius 5)) = i.val) ∧
        t.run (u '' {j | Fibonacci.record 0
          (SampleTable.start i + taps (SampleTable.order j)) = true}) = i.val := by
  obtain ⟨_, _, hu⟩ := install (le_refl (necklaceRadius 5))
    (not_relativelyDense_of_bounded (E := {v}) Bornology.isBounded_singleton) 4
  obtain ⟨t, ht, h⟩ := decoder (by decide : 0 < 4) hu.1 (by decide : 2 * 4 ≤ 2 ^ 3)
  refine ⟨_, hu, t, ht, fun i ↦ ⟨fun z hz ↦ h i _ (hu.2 i z hz), h i _ fun j ↦ ?_⟩⟩
  rw [hu.injective le_rfl |>.mem_set_image, mem_ofPred_eq, SampleTable.row_eq,
    SampleTable.interval, row_true]

#print axioms no_taps
#print axioms no_periodic_tail
#print axioms block_cycle
#print axioms alternating_control
#print axioms nine_cycle
#print axioms hit_list
#print axioms budgets
#print axioms letters
#print axioms plate_languages
#print axioms plate_support
#print axioms plate_tree
#print axioms common_table
#print axioms Installed.depth_iff
#print axioms SampleTable.path_valid
#print axioms SampleTable.return_length_eq
#print axioms SampleTable.first_difference
#print axioms SampleTable.rational_periodic
#print axioms SampleTable.column_eq

end TDCSG.Tiling.PatternReview
