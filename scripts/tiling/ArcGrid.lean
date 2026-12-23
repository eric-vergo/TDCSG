/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Sharp rational slope and tap budget checks -/

open TDCSG.Five TDCSG.Supercritical TDCSG.CriticalRadius.Sturmian
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Walls.SwitchTable TDCSG.Tiling TDCSG.Tiling.ArcTest TDCSG.Tiling.ArcGrid

namespace TDCSG.Tiling.ArcGridCheck

private abbrev square := PatternSynthesis.row (m := 2)

/-- All four rows exist even with any fixed column mask, but need span three. -/
theorem square_span (v : Word 2) (B : ℕ) :
    (∃ tap, SpanLE tap B ∧ ReadsAt (masked square v) (2 / 7) tap) ↔ 3 ≤ B := by
  have hyes : ∀ b : Word 2, ∃ s : Fin 2 → Fin 7,
      (∃ j, (s j).val = 0) ∧ (∀ j, (s j).val ≤ 3) ∧
        GridReads (masked square b) 2 7 (fun j ↦ (s j).val) := by
    unfold GridReads
    decide
  have hno : ∀ b : Word 2, ¬ ∃ s : Fin 2 → Fin 7,
      (∃ j, (s j).val = 0) ∧ (∀ j, (s j).val ≤ 2) ∧
        GridReads (masked square b) 2 7 (fun j ↦ (s j).val) := by
    unfold GridReads
    decide
  rw [show (2 / 7 : ℝ) = ((2 : ℕ) : ℝ) / ((7 : ℕ) : ℝ) by norm_num,
    span_iff (by decide) (by decide)]
  constructor
  · rintro ⟨s, hz, hs, h⟩
    by_contra! hB
    exact hno v ⟨s, hz, fun j ↦ (hs j).trans (by omega), h⟩
  · intro hB
    obtain ⟨s, hz, hs, h⟩ := hyes v
    exact ⟨s, hz, fun j ↦ (hs j).trans hB, h⟩

/-- Four phase cells still cannot realize the square when a column is true on
only one cell. The obstruction holds for every mask and every tap list. -/
theorem square_quarter_fails (v : Word 2) :
    ¬ ∃ tap, ReadsAt (masked square v) (1 / 4) tap := by
  have hno : ∀ b : Word 2, ¬ ∃ s : Fin 2 → Fin 4,
      GridReads (masked square b) 1 4 (fun j ↦ (s j).val) := by
    unfold GridReads
    decide
  rintro ⟨tap, h⟩
  rw [show (1 / 4 : ℝ) = ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) by norm_num] at h
  let s (j : Fin 2) : Fin 4 := ⟨tap j % 4, Nat.mod_lt _ (by decide)⟩
  exact hno v ⟨s, (readsAt_iff_gridReads (by decide)).mp ((readsAt_mod_taps (by decide)).mpr h)⟩

/-- At phase `5/7` the true arc starts, while the upper end wraps out of that arc. -/
theorem endpoint_tie : bit (2 / 7) (5 / 7) 0 = true ∧ bit (2 / 7) (5 / 7) 1 = false := by
  have hf : ⌊((7 : ℕ) : ℝ) * (5 / 7)⌋ = ((5 : ℕ) : ℤ) := by norm_num
  constructor
  · rw [show (2 / 7 : ℝ) = ((2 : ℕ) : ℝ) / ((7 : ℕ) : ℝ) by norm_num,
      bit_eq_gridBit (by decide) hf]
    decide
  · rw [show (2 / 7 : ℝ) = ((2 : ℕ) : ℝ) / ((7 : ℕ) : ℝ) by norm_num,
      bit_eq_gridBit (by decide) hf]
    decide

private def scrambled : Fin (2 * 2) → Word 2 := square ∘ Equiv.swap 1 2

/-- The same rows in a different order have arbitrary-phase witnesses, but
no increasing phases can cross the two-bit first edge. -/
theorem scrambled_order (v : Word 2) :
    (∃ tap, ReadsAt (masked scrambled v) (2 / 7) tap) ∧
      ¬ Ordered (masked scrambled v) (2 / 7) := by
  constructor
  · obtain ⟨tap, -, h⟩ := (square_span v 3).mpr le_rfl
    exact ⟨tap, fun i ↦ h (Equiv.swap 1 2 i)⟩
  · rintro ⟨tap, x, hx, hs, h⟩
    have hi : Function.Injective scrambled :=
      (PatternSynthesis.row_injective 2).comp (Equiv.swap _ _).injective
    obtain ⟨e, he, -⟩ := phase_order hx.monotone (fun i ↦ ⟨(hs i).1.le, (hs i).2⟩) h hi
    obtain ⟨j, -, hj⟩ := he.unique_change 0
    exact (show (0 : Fin 2) ≠ 1 by decide) ((hj 0 (by decide)).trans (hj 1 (by decide)).symm)

/-- The sharp span obstruction occurs on distinct sensors surviving any permitted
erasure, including at the radius where the packets first coexist. -/
theorem square_installed {r : ℝ} {E : Set ℂ}
    (hr : necklaceRadius 5 ≤ r) (hE : ¬ RelativelyDense E) (v : Word 2) :
    ∃ (u : Fin 2 → ℂ) (b : Word 2), Function.Injective u ∧ Installed r E u b square ∧
      Ordered (masked square v) (2 / 7) ∧
      ∀ B, (∃ tap, SpanLE tap B ∧ ReadsAt (masked square v) (2 / 7) tap) ↔ 3 ≤ B := by
  let e : Fin 2 × Bool ≃ Fin (2 * 2) := (consecutive 2).trans (Equiv.swap 1 2)
  have he : ∀ i, square i = walk e (fun _ ↦ false) i.val := by
    unfold e
    decide
  obtain ⟨a, -, ha, h⟩ := install hr hE e (fun _ ↦ false)
  rw [← show square = (fun i ↦ walk e (fun _ ↦ false) i.val) from funext he] at h
  have hi := PatternSynthesis.row_injective 2
  have hmass : AtMass (masked square v) 2 7 := by
    obtain ⟨tap, -, hread⟩ := (square_span v 3).mpr le_rfl
    exact ((readsAt_iff_gridReads (by decide)).mp hread).atMass
      (by decide) (by decide) (by decide) (masked_injective hi v)
  exact ⟨_, _, ha, h, (ArcGrid.ordered_installed_iff (by decide) (by decide) (by decide)
    (by decide) hi hr hE).mpr ⟨hmass, _, _, h⟩, square_span v⟩

/-- At denominator nine, the criterion handles tap values beyond one period,
and accepts either order of the taps. -/
theorem square_nine (v : Word 2) :
    ReadsAt (masked square v) (2 / 9) (fun j ↦ if j = 0 then 13 else 9) ∧
      ¬ ReadsAt (masked square v) (2 / 9) (fun j ↦ if j = 0 then 9 else 12) := by
  have hcast : (9 : ℝ) = ((2 * 4 + 1 : ℕ) : ℝ) := by norm_num
  rw [hcast, square_taps_iff (by decide), square_taps_iff (by decide)]
  decide

/-- One installed square gives an unbounded family of sharp span obstructions,
with the same physical sites and arbitrary mechanical masks. -/
theorem square_installed_family {r : ℝ} {E : Set ℂ}
    (hr : necklaceRadius 5 ≤ r) (hE : ¬ RelativelyDense E) :
    ∃ (u : Fin 2 → ℂ) (b : Word 2), Function.Injective u ∧ Installed r E u b square ∧
      ∀ n : ℕ, 2 ≤ n → ∀ v : Word 2,
        Ordered (masked square v) (2 / ((2 * n + 1 : ℕ) : ℝ)) ∧
        ∀ B, (∃ tap, SpanLE tap B ∧
          ReadsAt (masked square v) (2 / ((2 * n + 1 : ℕ) : ℝ)) tap) ↔ n ≤ B := by
  obtain ⟨u, b, hu, h, -, -⟩ := square_installed hr hE (fun _ ↦ false)
  refine ⟨u, b, hu, h, fun n hn v ↦ ⟨?_, fun _ ↦ square_span_iff hn v⟩⟩
  obtain ⟨tap, -, hread⟩ := (square_span_iff hn v).mpr (le_refl n)
  have hc : Nat.Coprime 2 (2 * n + 1) := Nat.coprime_two_left.mpr ⟨n, by omega⟩
  have hpq : 2 < 2 * n + 1 := by omega
  have hi := PatternSynthesis.row_injective 2
  have hmass := ((readsAt_iff_gridReads hpq).mp hread).atMass
    (by decide) (by decide) hpq (masked_injective hi v)
  exact (ArcGrid.ordered_installed_iff (by decide) (by decide) hpq hc hi hr hE).mpr
    ⟨hmass, u, b, h⟩

#print axioms bit_eq_gridBit
#print axioms readsAt_iff_gridReads
#print axioms GridReads.atMass
#print axioms AtMass.witnesses
#print axioms ArcGrid.ordered_iff
#print axioms ArcGrid.unordered_iff
#print axioms ArcGrid.ordered_installed_iff
#print axioms ArcGrid.sensor_iff
#print axioms ArcGrid.menu_iff
#print axioms span_iff_largestGap
#print axioms square_span
#print axioms square_quarter_fails
#print axioms endpoint_tie
#print axioms scrambled_order
#print axioms square_installed
#print axioms square_grid_iff
#print axioms square_taps_iff
#print axioms square_span_iff
#print axioms square_nine
#print axioms square_installed_family

end TDCSG.Tiling.ArcGridCheck
