/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/

import TDCSG.Continuation.TwelfthGap

/-!
# The last surviving local test and recovery across two odd levels
-/

open ComplexConjugate
open TDCSG.Continuation.ThermalCover TDCSG.Continuation.RealThermal.Half
open TDCSG.Continuation.RealThermal.Half.Twelfth

noncomputable section

private def terms : List Pair :=
  [(12, 12), (0, 0), (2, 2), (2, 2), (4, 4), (6, 6), (4, 4), (2, 2), (6, 6), (4, 4),
    (8, 8), (2, 10), (6, 6), (4, 4), (4, 4), (8, 8), (8, 8), (2, 2), (6, 6), (4, 4),
    (10, 10), (4, 4), (4, 0), (0, 6)]

private def X (i : ℕ) := terms[i]!.1
private def Y (i : ℕ) := terms[i]!.2

private def rev (x y : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => (rev x y i + x (i + 1) + y (i + 1)) / 2

example : X 2 ∈ initial ∧ Y 2 ∈ initial ∧ X 2 ≠ 12 ∧ X 1 = 0 ∧ Y 1 = 0 ∧
    ∀ i j : Fin 24, i.val * j.val < 24 →
      X (i.val * j.val) = mul (X i) (X j) ∧ Y (i.val * j.val) = mul (Y i) (Y j) := by
  decide +kernel

private theorem checkPrefix (x y : ℕ → ℤ)
    (h : ∀ i : Fin 24, |forward x y i| < 4 ∧
      (1 ≤ i.val → 2 * rev x y i = rev x y (i.val - 1) + x i + y i)) :
    Prefix x y true 23 (rev x y) :=
  ⟨rfl, fun i hi ↦ (h ⟨i, by omega⟩).1, fun i hi hi' ↦ (h ⟨i, by omega⟩).2 hi⟩

/-- Opposite reflected signs survive the local conditions through 23. -/
example : Prefix (read X) (read Y) true 23 (rev (read X) (read Y)) ∧
    Prefix (root X) (root Y) true 23 (rev (root X) (root Y)) ∧
    ∀ i ≤ 23, |forward (root X) (root Y) i| < 2 := by
  refine ⟨checkPrefix _ _ (by decide +kernel), checkPrefix _ _ (by decide +kernel), ?_⟩
  have h : ∀ i : Fin 24, |forward (root X) (root Y) i| < 2 := by decide +kernel
  exact fun i hi ↦ h ⟨i, by omega⟩

/-- This witness fails the forward test at 24, whose phases are forced by 2 and 12. -/
example : ¬ |2 * forward (read X) (read Y) 23 + (digit (mul (X 2) (X 12)) : ℤ) -
    digit (mul (Y 2) (Y 12))| < 4 := by decide +kernel

example (χ : DirichletCharacter ℂ 13) (ψ : DirichletCharacter ℂ 7) :
    (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re ↔
      (∀ i : ℕ, χ i = ψ i) ∨ (∀ i : ℕ, χ i = conj (ψ i)) :=
  Twelfth.kernel_eq_iff (allowed_of_totient_dvd χ (by rw [Nat.totient_prime (by decide)]))
    (allowed_of_totient_dvd ψ (by rw [Nat.totient_prime (by decide)]; decide))

#print axioms Twelfth.obstruction
#print axioms Twelfth.kernel_eq_iff
#print axioms Twelfth.series_eq_iff
#print axioms Twelfth.rational_eq_iff
#print axioms Twelfth.prime_gap
