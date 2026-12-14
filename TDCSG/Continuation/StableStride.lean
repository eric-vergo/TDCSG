/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.StableStrideEndpoint
public import TDCSG.Continuation.StableStrideLevel
public import TDCSG.Continuation.StableStrideSelection
public import TDCSG.Physics.PulseMatrix

/-!
# Recovering the maximal extension from measured strides

For a binary record with a unique rise, the invertible tables pick out the
unit strides. Their transposed restrictions prescribe the action on observables.
An equality between measured matrix products tests the support of row one.
-/

@[expose] public section

noncomputable section

open Module
open TDCSG.Physics.Pulse

namespace TDCSG.Continuation.StableStride

variable {N : ℕ} [NeZero N] {s : ZMod N → Prop}

theorem unit_iff (h : Single s) (n : ZMod N) : IsUnit n ↔ (table s n).det ≠ 0 := by
  refine ⟨?_, fun hn ↦ by_contra fun hnu ↦ hn (h.nonunit hnu)⟩
  rintro ⟨u, rfl⟩
  rw [h.unit]
  exact Units.ne_zero _

/-- The transpose of the measured unit block acts on observables. -/
theorem measured_translate (h : Single s) (u : (ZMod N)ˣ) (f : Space (ZMod N)) (x : (ZMod N)ˣ) :
    (∑ y : (ZMod N)ˣ, (table s u y x : ℂ) * f y) = translate u f x := by
  have he (y : (ZMod N)ˣ) : (y : ZMod N) = u * (x : ZMod N) ↔ y = x * u := by
    rw [mul_comm, ← Units.val_mul, Units.val_inj]
  simp [h.entry, he, translate]

theorem table_pow (h : Single s) (n : ZMod N) (k : ℕ) :
    table s n ^ k = table s (n ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, h.one]
  | succ k ih => rw [pow_succ, ih, h.mul, pow_succ]

theorem table_injective (h : Single s) : Function.Injective (table s) := by
  intro n m he
  have hh := congrArg (fun t ↦ t n 1) he
  simpa [h.entry] using hh

/-- The possible outputs at input one are tested by equality of measured products. -/
theorem table_test (h : Single s) (n : ZMod N) (k : ℕ) (u : (ZMod N)ˣ) :
    table s u * table s n ^ k = table s n ^ (k + 1) ↔ ↑u * n ^ k = n ^ (k + 1) := by
  rw [table_pow h, table_pow h, h.mul, (table_injective h).eq_iff]

/-- Stationarity can be read from the set of rows hit by the successive powers. -/
theorem table_image (h : Single s) (n : ZMod N) (k : ℕ) :
    {i | ∃ j, (table s n ^ k) i j = 1} = Set.range (fun x ↦ n ^ k * x) := by
  ext i
  simp [table_pow h, h.entry, eq_comm]

/-- The first feasible depth needs no access to the hidden phases. -/
theorem table_feasible (h : Single s) (n : ZMod N) (k : ℕ) :
    (∃ u : (ZMod N)ˣ, table s u * table s n ^ k = table s n ^ (k + 1)) ↔
      Stationary n k := by
  simp only [table_test h, endpoint_exists_iff]

/-- Testing the first row at any stationary depth is equivalent to maximal rank. -/
theorem table_maximal (h : Single s) {B : ZMod N →* End ℂ (Space (ZMod N))}
    (hB : Extends B) {n : ZMod N} {k : ℕ} (hk : Stationary n k) :
    (∀ (f : Space (ZMod N)) (c : ℂ),
      (∀ u : (ZMod N)ˣ, table s u * table s n ^ k = table s n ^ (k + 1) → f u = c) →
        B n f 1 = c) ↔
      finrank ℂ (LinearMap.range (B n)) = (Nat.card (image n)).totient := by
  simp only [table_test h, hk.test, ← cycle_rank, hB.rank_eq_iff]
  exact hB.local_iff n

end TDCSG.Continuation.StableStride
