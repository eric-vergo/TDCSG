/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

open TDCSG.Tiling TDCSG.Tiling.ArcGrid TDCSG.Tiling.ArcTest
open TDCSG.Tiling.PatternSynthesis TDCSG.Tensor.CrossingPower
open TDCSG.Smoothing.Horseshoe.Rim
open TDCSG.Smoothing.Horseshoe.Rim.RimShift
open TDCSG.Smoothing.Horseshoe.Rim.RimShift.Centered

namespace ClockReview

/-! ## Tap-language scope -/

/-- A noncentral slope realizes some maximal table and excludes the twice-through table. -/
theorem noncentral_odd :
    TapDomino.Full 5 4 11 ∧
      ¬ ∃ tap : Fin 5 → ℕ, SpanLE tap 8 ∧
        ReadsAt (masked row (fun _ : Fin 5 ↦ false)) ((4 : ℝ) / 11) tap := by
  constructor
  · apply (TapDomino.full_iff_divisibility (by decide) (by decide) (by decide)
      (by decide)).2
    decide
  · intro h
    have hm := (TapDomino.twice_iff (m := 5) (p := 4) (by decide) (by decide)
      (by decide) (by decide) (fun _ ↦ false)).1 h
    omega

private def oddTap (j : Fin 8) : ℕ := (![0, 1, 3, 5, 7, 10, 12, 15] : Fin 8 → ℕ) j

private def oddGridWords : Finset (Fin 8 → Bool) :=
  (Finset.univ : Finset (Fin 17)).image fun k j ↦ gridBit 3 17 k.val (oddTap j)

private theorem oddGridWords_card : oddGridWords.card = 15 := by decide

/-- Below maximality, other taps can outperform the canonical progression. -/
theorem canonical_submaximal :
    (language ((3 : ℝ) / 17) (fun j : Fin 8 ↦ 2 * j.val)).card = 14 ∧
      15 ≤ (language ((3 : ℝ) / 17) oddTap).card ∧ ¬ TapDomino.Full 8 3 17 := by
  refine ⟨?_, ?_, ?_⟩
  · exact TapDomino.count (m := 8) (p := 3) (by decide) (by decide) (by decide) (by decide)
  · classical
    refine oddGridWords_card.ge.trans ?_
    apply Finset.card_le_card
    intro w hw
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (k.val : ℝ) / 17, fun j ↦ ?_⟩
    apply bit_eq_gridBit (by decide)
    change ⌊(17 : ℝ) * ((k.val : ℝ) / 17)⌋ = (k.val : ℤ)
    rw [mul_comm, div_mul_cancel₀ _ (by norm_num : (17 : ℝ) ≠ 0), Int.floor_natCast]
  · intro h
    have hh := (TapDomino.full_iff_divisibility (m := 8) (p := 3) (by decide)
      (by decide) (by decide) (by decide)).1 h
    exact (by decide : ¬ (3 = 8 ∨ ¬ 3 ∣ 8 ∧ ¬ 3 ∣ 9)) hh

/-- At width one the even-denominator extreme actually attains the maximum. -/
theorem width_one_even : TapDomino.Full 1 1 2 :=
  (TapDomino.full_even_iff (by decide) (by decide) (by decide) (by decide)).2 (Or.inl rfl)

/-- The central numerator still excludes a mask outside the row set. -/
theorem central_forbidden_mask :
    ¬ ∃ tap : Fin 3 → ℕ, SpanLE tap 4 ∧
      ReadsAt (masked row ![false, true, false]) ((3 : ℝ) / 7) tap := by
  intro h
  have hm := (TapDomino.twice_iff (m := 3) (p := 3) (by decide) (by decide)
    (by decide) (by decide) ![false, true, false]).1 h
  obtain ⟨i, hi⟩ := hm.2.2
  fin_cases i <;> simp [row, funext_iff, Fin.forall_fin_succ] at hi

/-! ## Unknown cyclic origin -/

private def leftBlock : List (Fin 3) := [0, 0, 0, 2, 2]
private def rightBlock : List (Fin 3) := [0, 0, 1, 2, 2]
private def firstWord : List (Fin 3) := leftBlock ++ 1 :: rightBlock
private def secondWord : List (Fin 3) := rightBlock ++ 1 :: leftBlock
private def openStep (a b : Fin 3) : Prop := a ≠ 2 ∨ b ≠ 0

/-- The unsigned residues and the integer rise weight can both agree across rival seams. -/
theorem zero_difference_exchange :
    Guard 0 2 firstWord ∧ Guard 0 2 secondWord ∧
      firstWord.IsChain openStep ∧ secondWord.IsChain openStep ∧ ¬ openStep 2 0 ∧
      firstWord ≠ secondWord ∧ Clash firstWord secondWord ∧
      tag (Equiv.refl (Fin 3)) 2 10 firstWord = tag (Equiv.refl (Fin 3)) 2 10 secondWord ∧
      Deletion.weight (Deletion.rise (firstWord ++ [2])) =
        Deletion.weight (Deletion.rise (secondWord ++ [2])) := by
  refine ⟨⟨[0, 2, 2, 1, 0, 0, 1], rfl⟩, ⟨[1, 2, 2, 1, 0, 0, 0], rfl⟩,
    ?_, ?_, ?_, ?_, ⟨5, by decide, 5, by decide, 5, rfl⟩, ?_, ?_⟩
  · simp [firstWord, leftBlock, rightBlock, openStep, List.isChain_cons_cons]
  · simp [secondWord, leftBlock, rightBlock, openStep, List.isChain_cons_cons]
  · simp [openStep]
  · decide
  · decide
  · decide

/-- Equal centered scores allow different minimum rotations without strict positivity. -/
theorem tied_centered_rotations :
    let s : Bool → ℚ := fun _ ↦ 0
    let x := [false, true]
    let y := [true, false]
    List.IsRotated x y ∧ x ≠ y ∧
      (∀ j, 0 ≤ centered s (mean s x) (x.take j)) ∧
      (∀ j, 0 ≤ centered s (mean s y) (y.take j)) ∧ ¬ Positive s x := by
  refine ⟨⟨1, rfl⟩, by decide, ?_, ?_, ?_⟩
  · intro j
    cases j with
    | zero => norm_num [centered, mean, total]
    | succ j => cases j <;> norm_num [centered, mean, total]
  · intro j
    cases j with
    | zero => norm_num [centered, mean, total]
    | succ j => cases j <;> norm_num [centered, mean, total]
  · intro h
    have hh := h 1 (by decide) (by decide)
    norm_num [centered, mean, total] at hh

/-- A concrete calibrated open code on the prime subsequence has at least 32 messages. -/
theorem open_prime_example :
    ∃ A, Separated (1 / 10000) (3 / 40000) 1 9 A ∧ 32 ≤ A.card := by
  have hb := intermediate_bounds (h := 1 / 10000) (ε := 3 / 40000) (n := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  obtain ⟨A, hA, hc⟩ := Bounds.prime (m := 3) hb (by decide)
  exact ⟨A, hA, by norm_num at hc; omega⟩

/-- At the same physical record length, the fine closed lower and upper bounds both apply. -/
theorem fine_closed_example :
    ∃ A, Separated (1 / 10000) (1 / 80000) 1 73 A ∧
      Closed id (1 / 10000) (1 / 80000) 1 73 A ∧ 449 ≤ A.card ∧
      A.card ≤ 18 * 9 ^ 74 / (37 * 309) + 74 ^ 2 * 18 ^ 50 := by
  obtain ⟨A, hsep, hclosed, hcard⟩ := fine_lower (h := 1 / 10000) (ε := 1 / 80000)
    (n := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) 6
  exact ⟨A, hsep, hclosed, by norm_num at hcard; omega,
    closed_fine_card_le (by decide) hclosed hsep⟩

open Filter
open scoped Topology in
theorem rim_exceptional_ratios :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 4 * 8 ^ (N - N / 3) / 7 ^ N) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 4 * 18 ^ (N - N / 3) / 9 ^ N) atTop (𝓝 0) :=
  ⟨exceptional_ratio_tendsto_zero (by norm_num) (by norm_num),
    exceptional_ratio_tendsto_zero (by norm_num) (by norm_num)⟩

#print axioms noncentral_odd
#print axioms canonical_submaximal
#print axioms width_one_even
#print axioms central_forbidden_mask
#print axioms zero_difference_exchange
#print axioms tied_centered_rotations
#print axioms open_prime_example
#print axioms fine_closed_example
#print axioms rim_exceptional_ratios

end ClockReview
