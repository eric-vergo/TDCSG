/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SpinMultisetRecovery
public import TDCSG.Physics.SignedEdge
import Mathlib.Tactic.Ring

/-!
# Tests on the signed side-count matrices

Five bins give an odd endpoint, two noncentral pairs and a cut after
the second bin. The tests use the full matrix, independently of the
two-dimensional transfer formula.
-/

@[expose] public section

open TDCSG.Physics.SignedEdge

namespace TDCSG.Physics.SpinMultiset

/-- Add signed multiplicity changes on the anti-diagonal only. -/
def changed {n : ℕ} (a : Fin (n + 1) → ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  fun i j ↦ transfer n i j + if i.rev = j then phase i * a i else 0

@[simp] theorem changed_zero (n : ℕ) :
    changed (0 : Fin (n + 1) → ℤ) = transfer n := by
  ext i j
  simp [changed]

private lemma zero_row {n : ℕ} {a : Fin (n + 1) → ℤ} (ha : a (Fin.last n) = -1)
    (j : Fin (n + 1)) : changed a (Fin.last n) j = 0 := by
  by_cases hj : j = 0
  · simp [changed, transfer, RadialScan.edge, ha, hj]
  · simp [changed, transfer, RadialScan.edge, hj, Ne.symm hj]

/-- Deleting the outgoing edge at the last bin hides every change at
the opposite end, simultaneously for every diagonal and every period. -/
theorem deleted_last {n : ℕ} {a b : Fin (n + 1) → ℤ}
    (ha : a (Fin.last n) = -1) (hb : b (Fin.last n) = -1)
    (h : ∀ i, i ≠ 0 → a i = b i) (p : ℕ) (i : Fin (n + 1)) :
    (changed a ^ p) i i = (changed b ^ p) i i := by
  by_cases hi : i = Fin.last n
  · subst i
    cases p with
    | zero => simp
    | succ p => simp only [pow_succ', Matrix.mul_apply, zero_row ha, zero_row hb, zero_mul]
  suffices ∀ k, (changed a ^ p) k i = (changed b ^ p) k i from this i
  induction p generalizing i with
  | zero => simp
  | succ p ih =>
    intro k
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = Fin.last n
    · simp [hj, zero_row ha, zero_row hb]
    · rw [ih j hj k]
      by_cases hj' : j = 0
      · simp [changed, hj', Ne.symm hi]
      · simp [changed, h j hj']

private lemma interior {n : ℕ} (a : Fin (n + 1) → ℤ) (i j : Fin (n + 1))
    (h : i.val + j.val < n) : changed a i j = phase i * 2 := by
  have hne : i.rev ≠ j := by
    simp only [Ne, Fin.ext_iff, Fin.val_rev]
    omega
  simp [changed, transfer, RadialScan.edge, h, hne]

/-- Two physical periods with an ordered four-bin mark read any directed
interior change, including a central loop. Bins are indexed from zero. -/
theorem ordered_four {n : ℕ} (a : Fin (n + 1) → ℤ) (i : Fin (n + 1))
    (hi : i ≠ 0) (hr : i ≠ Fin.last n) :
    changed a i i.rev * changed a i.rev 0 * changed a 0 0 * changed a 0 i =
      8 * (-1 : ℤ) ^ (n + 2) * (1 + a i) := by
  have hi' : i.val ≠ 0 := by simpa using hi
  have hr' : i.val ≠ n := by simpa [Fin.ext_iff] using hr
  have hs : changed a i i.rev = phase i * (1 + a i) := by
    simp [changed, transfer, RadialScan.edge_apply_rev, mul_add]
  have hp : phase i * phase i.rev = (-1 : ℤ) ^ (n + 2) := by
    unfold phase
    rw [← pow_add, show i.val + 1 + (i.rev.val + 1) = n + 2 by
      simp only [Fin.val_rev]
      omega]
  rw [hs, interior a i.rev 0 (by simp only [Fin.val_rev, Fin.val_zero]; omega),
    interior a 0 0 (by simp only [Fin.val_zero]; omega),
    interior a 0 i (by simp only [Fin.val_zero]; omega), ← hp,
    show phase (0 : Fin (n + 1)) = -1 by simp [phase]]
  ring

/-- Total and raw prefix for the first two bins. -/
def sample (a : Fin 5 → ℤ) (p : ℕ) : ℤ × ℤ :=
  let A := changed a ^ (2 * p)
  (A.trace, A 0 0 + A 1 1)

/-- Changing both directions on a pair makes its location visible at
period two, even though both depths pass the cut. -/
theorem reciprocal :
    sample ![1, 0, 0, 0, 1] 1 = (3, 1) ∧ sample ![0, 1, 0, 1, 0] 1 = (3, 1) ∧
    sample ![1, 0, 0, 0, 1] 2 = (35, 17) ∧ sample ![0, 1, 0, 1, 0] 2 = (3, 1) := by
  decide +kernel

/-- Reverse just one of two separated changes. -/
theorem reversal :
    sample ![1, 1, 0, 0, 0] 2 = (17, 8) ∧ sample ![1, 0, 0, 1, 0] 2 = (17, 8) := by
  decide +kernel

/-- An addition and a deletion evade the entire first-period test. -/
theorem cancellation :
    sample ![1, -1, 0, 0, 0] 1 = sample 0 1 ∧
    sample ![1, -1, 0, 0, 0] 2 = (9, 4) ∧ sample 0 2 = (5, 2) := by
  decide +kernel

end TDCSG.Physics.SpinMultiset
