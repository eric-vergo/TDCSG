/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Tiling
import TDCSG.Tensor

open TDCSG TDCSG.Five TDCSG.Supercritical TDCSG.CriticalRadius.Sturmian
open TDCSG.Walls.SwitchTable TDCSG.Tiling.StarTable
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis

namespace StarTableChecks

variable {d : ℕ} {r : ℝ} {E : Set ℂ}

/-- The same injective table works as a stable partition menu and a chart installation,
but no mechanical phase family supplies it, even with a new mask. -/
theorem common_star (hd : 3 ≤ d) (hr : necklaceRadius 5 ≤ r) (hE : ¬ RelativelyDense E)
    (p : ℂ) (hp : p ∈ closedUnion (necklaceRadius 5)) :
    ∃ (z : Fin (d + 1) × Site → ℂ) (a : Fin (d + 1) → Label),
      (∀ x, z x ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) p) ∧
      StableTable z (row d) ∧
      (∀ j, Label.weight (a j) = 0) ∧ Function.Injective (Label.internal ∘ a) ∧
      Installed r E (Label.internal ∘ a) (fun _ ↦ false) (row d) ∧
      Function.Injective (row d) ∧
      ∀ (s : ℝ) (tap : Fin (d + 1) → ℕ) (mask : Word (d + 1)),
        ¬ ∀ i, ∃ x, ∀ j, bit s x (tap j) = (mask j ^^ row d i j) := by
  obtain ⟨z, a, ho, ht, hw, hi, h⟩ := common_walk hr (Nat.succ_pos d) hE p hp
    (order d) (fun _ ↦ false)
  exact ⟨z, a, ho, ht, hw, hi, h, row_injective d, not_mechanical hd⟩

theorem four_sites :
    ∃ (z : Fin 4 × Site → ℂ) (a : Fin 4 → Label),
      StableTable z (row 3) ∧
      Installed (necklaceRadius 5) ∅ (Label.internal ∘ a) (fun _ ↦ false) (row 3) := by
  have hp : leftCenter ∈ closedUnion (necklaceRadius 5) :=
    Or.inl (Metric.mem_closedBall_self (by linarith [two_lt_necklaceRadius_five]))
  have hE : ¬ RelativelyDense ∅ := by simp [RelativelyDense]
  obtain ⟨z, a, -, ht, -, -, h, -⟩ := common_star (d := 3) le_rfl le_rfl hE _ hp
  exact ⟨z, a, ht, h⟩

theorem eight_rows :
    (List.finRange 8).map (fun i ↦ ((order 3).symm i).1.val) = [0, 1, 2, 3, 2, 1, 0, 3] ∧
    (List.finRange 8).map (fun i ↦ String.ofList ((List.finRange 4).map
      (fun j ↦ if row 3 i j then '1' else '0'))) =
      ["0000", "1000", "1100", "1110", "1111", "1101", "1001", "0001"] := by
  decide

/-- Even rearranging rows and columns and allowing a separate limit word at each
row cannot help. -/
theorem no_permuted_limit (hd : 3 ≤ d) (p : Equiv.Perm (Fin (2 * (d + 1))))
    (q : Equiv.Perm (Fin (d + 1))) (a : ℝ) (tap : Fin (d + 1) → ℕ) (mask : Word (d + 1)) :
    ¬ ∀ i, ∃ w ∈ closure (Set.range (bit a)), ∀ j,
      w (tap j) = (mask j ^^ row d (p i) (q j)) := by
  intro h
  apply not_in_closure hd a (tap ∘ q.symm) (mask ∘ q.symm)
  intro i
  obtain ⟨w, hw, he⟩ := h (p.symm i)
  exact ⟨w, hw, fun j ↦ by simpa using he (q.symm j)⟩

/-- At three sites the polarity change between the first two taps is necessary. -/
theorem three_mask {a : ℝ} {tap : Fin 3 → ℕ} {mask : Word 3}
    (h : ∀ i, ∃ x, ∀ j, bit a x (tap j) = (mask j ^^ row 2 i j)) :
    mask 0 ≠ mask 1 :=
  (mask_injective h).ne (by decide : (0 : Fin 2) ≠ 1)

theorem three_control (i : Fin 6) (j : Fin 3) :
    let t := (![0, 8, 3, 1, 4, 2] i : ℕ) + ![0, 4, 2] j
    let w := (![false, true, false] j ^^ row 2 i j)
    Physics.Fibonacci.record 0 t = w ∧ bit (8 / 13) 0 t = w := by
  obtain ⟨k, hk, hw⟩ := (by decide : ∀ (i : Fin 6) (j : Fin 3), ∃ k : Fin 16,
    ![0, 8, 3, 1, 4, 2] i + ![0, 4, 2] j = k.val ∧
    Tiling.SampleTable.returnBits k = (![false, true, false] j ^^ row 2 i j)) i j
  dsimp only
  rw [hk, Tiling.SampleTable.prefix_eq, Tiling.SampleTable.rational_prefix_eq, hw]
  exact ⟨rfl, rfl⟩

#print axioms state_injective
#print axioms row_index
#print axioms row_injective
#print axioms range_row
#print axioms Tiling.StarTable.install
#print axioms exchange
#print axioms reverse_pair
#print axioms mask_injective
#print axioms not_mechanical
#print axioms not_in_closure
#print axioms small
#print axioms mechanical_iff
#print axioms common_star
#print axioms four_sites
#print axioms eight_rows
#print axioms no_permuted_limit
#print axioms three_mask
#print axioms three_control

end StarTableChecks
