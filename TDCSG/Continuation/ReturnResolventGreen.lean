/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.RadialScan
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A finite Green matrix for the saturated return operator

The kernel is a sum of two reflected solutions of a second-order recurrence.
Clearing the denominator keeps the identity valid over any commutative ring.
-/

@[expose] public section

open Matrix TDCSG.Physics.RadialScan
open scoped Matrix

namespace TDCSG.Continuation.ReturnResolvent

variable {R : Type*} [CommRing R] {n : ℕ} (w : R)

/-- A solution of the homogeneous recurrence away from zero, odd about the midpoint. -/
def wave (m d : ℕ) : R := w ^ d - w ^ (2 * m - d)

private theorem wave_step {m d : ℕ} (hd : d + 2 ≤ 2 * m) :
    (1 + w ^ 2) * wave w m (d + 1) =
      w * (wave w m d + wave w m (d + 2)) := by
  unfold wave
  rw [show 2 * m - d = 2 * m - (d + 2) + 2 by omega,
    show 2 * m - (d + 1) = 2 * m - (d + 2) + 1 by omega]
  simp only [pow_succ]
  ring

private theorem wave_reflect {m d : ℕ} (hd : d ≤ 2 * m) :
    wave w m (2 * m - d) = -wave w m d := by
  unfold wave
  rw [Nat.sub_sub_self hd, neg_sub]

/-- Sum of a source and its image at the left boundary, in one-based indices. -/
def imageSum (m i j : ℕ) : R :=
  wave w m (i - j + (j - i)) + wave w m (i + j - 1)

private theorem imageSum_step (i j : Fin (n + 1)) :
    (1 + w ^ 2) * imageSum w (n + 1) (i.val + 1) (j.val + 1) -
      w * (imageSum w (n + 1) i.val (j.val + 1) +
        imageSum w (n + 1) (i.val + 2) (j.val + 1)) =
    if i = j then (1 - w ^ 2) * (1 + (w ^ 2) ^ (n + 1)) else 0 := by
  have hi := i.isLt
  have hj := j.isLt
  have hs := wave_step w (m := n + 1) (d := i.val + j.val) (by omega)
  unfold imageSum
  rw [show i.val + 1 + (j.val + 1) - 1 = i.val + j.val + 1 by omega,
    show i.val + (j.val + 1) - 1 = i.val + j.val by omega,
    show i.val + 2 + (j.val + 1) - 1 = i.val + j.val + 2 by omega]
  rcases lt_trichotomy i.val j.val with h | h | h
  · rw [ite_eq_right (by simp only [Fin.ext_iff]; omega),
      show i.val + 1 - (j.val + 1) + (j.val + 1 - (i.val + 1)) = j.val - i.val - 1 + 1 by omega,
      show i.val - (j.val + 1) + (j.val + 1 - i.val) = j.val - i.val - 1 + 2 by omega,
      show i.val + 2 - (j.val + 1) + (j.val + 1 - (i.val + 2)) = j.val - i.val - 1 by omega]
    linear_combination hs + wave_step w (m := n + 1) (d := j.val - i.val - 1) (by omega)
  · obtain rfl := Fin.ext h
    rw [ite_eq_left rfl, show i.val + 1 - (i.val + 1) + (i.val + 1 - (i.val + 1)) = 0 by omega,
      show i.val - (i.val + 1) + (i.val + 1 - i.val) = 1 by omega,
      show i.val + 2 - (i.val + 1) + (i.val + 1 - (i.val + 2)) = 1 by omega]
    have hw : (1 + w ^ 2) * wave w (n + 1) 0 - w * (wave w (n + 1) 1 + wave w (n + 1) 1) =
        (1 - w ^ 2) * (1 + (w ^ 2) ^ (n + 1)) := by
      rw [← pow_mul]
      simp only [wave, Nat.sub_zero]
      rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, show 2 * (n + 1) = 2 * n + 2 by omega]
      simp only [pow_succ]
      ring
    linear_combination hs + hw
  · rw [ite_eq_right (by simp only [Fin.ext_iff]; omega),
      show i.val + 1 - (j.val + 1) + (j.val + 1 - (i.val + 1)) = i.val - j.val - 1 + 1 by omega,
      show i.val - (j.val + 1) + (j.val + 1 - i.val) = i.val - j.val - 1 by omega,
      show i.val + 2 - (j.val + 1) + (j.val + 1 - (i.val + 2)) = i.val - j.val - 1 + 2 by omega]
    linear_combination hs + wave_step w (m := n + 1) (d := i.val - j.val - 1) (by omega)

/-- The Green numerator, indexed by the same bins as the edge matrix. -/
def green (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ imageSum w (n + 1) (i.val + 1) (j.val + 1)

theorem green_diag (i : Fin (n + 1)) :
    green w n i i = 1 - (w ^ 2) ^ (n + 1) + w * ((w ^ 2) ^ i.val - (w ^ 2) ^ (n - i.val)) := by
  have hi := i.isLt
  simp only [← pow_mul]
  simp only [green, Matrix.of_apply, imageSum, Nat.sub_self, zero_add, wave, pow_zero,
    Nat.sub_zero, show i.val + 1 + (i.val + 1) - 1 = 2 * i.val + 1 by omega,
    show 2 * (n + 1) - (2 * i.val + 1) = 2 * (n - i.val) + 1 by omega, pow_succ]
  ring

private theorem left_end (j : Fin (n + 1)) :
    imageSum w (n + 1) 0 (j.val + 1) = imageSum w (n + 1) 1 (j.val + 1) := by
  simp [imageSum, add_comm]

private theorem right_end (j : Fin (n + 1)) :
    imageSum w (n + 1) (n + 2) (j.val + 1) = -imageSum w (n + 1) (n + 1) (j.val + 1) := by
  have hj := j.isLt
  unfold imageSum
  rw [show n + 2 - (j.val + 1) + (j.val + 1 - (n + 2)) =
      2 * (n + 1) - (n + 1 + (j.val + 1) - 1) by omega, wave_reflect w (by omega),
    show n + 2 + (j.val + 1) - 1 =
      2 * (n + 1) - (n + 1 - (j.val + 1) + (j.val + 1 - (n + 1))) by omega,
    wave_reflect w (by omega), neg_add_rev]

private theorem lower_mul (i j : Fin (n + 1)) :
    ((upperShift R n)ᵀ * green w n) i j =
      imageSum w (n + 1) i.val (j.val + 1) -
        (if i.val = 0 then 1 else 0) * green w n i j := by
  rw [Matrix.mul_apply]
  by_cases h : i.val = 0
  · simp [upperShift, green, h, left_end]
  · let k : Fin (n + 1) := ⟨i.val - 1, by omega⟩
    have he (l : Fin (n + 1)) : l.val + 1 = i.val ↔ l = k := by
      simp only [Fin.ext_iff, k]
      omega
    simp [upperShift, he, green, h, k, ite_mul, Nat.sub_add_cancel (show 1 ≤ i.val by omega)]

private theorem upper_mul (i j : Fin (n + 1)) :
    (upperShift R n * green w n) i j =
      imageSum w (n + 1) (i.val + 2) (j.val + 1) +
        (if i.val = n then 1 else 0) * green w n i j := by
  rw [Matrix.mul_apply]
  have hi := i.isLt
  by_cases h : i.val = n
  · simp [upperShift, green, h, right_end, show ∀ k : Fin (n + 1), n + 1 ≠ k.val by
      intro k; omega]
  · let k : Fin (n + 1) := ⟨i.val + 1, by omega⟩
    have he (l : Fin (n + 1)) : i.val + 1 = l.val ↔ l = k := by
      simp only [Fin.ext_iff, k, eq_comm]
    simp [upperShift, he, green, h, k, ite_mul]

/-- Cleared Green identity. Both endpoint adjustments apply in size one. -/
theorem green_identity (n : ℕ) :
    w • (scaledInverse R n * green w n) + (w - 1) ^ 2 • green w n =
      ((1 - w ^ 2) * (1 + (w ^ 2) ^ (n + 1))) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
  ext i j
  simp only [scaledInverse, Matrix.sub_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, Matrix.diagonal_mul, lower_mul, upper_mul, Matrix.one_apply, mul_ite,
    mul_one, mul_zero]
  rw [← imageSum_step]
  simp only [green, Matrix.of_apply]
  ring

end TDCSG.Continuation.ReturnResolvent
