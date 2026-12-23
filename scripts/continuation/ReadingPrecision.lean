/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/

import TDCSG.Continuation.ReadingPrecision

open ComplexConjugate TDCSG.Continuation TDCSG.Continuation.ThermalCover
open TDCSG.Continuation.RealThermal.Half.Twelfth
open TDCSG.Physics.DoublingTensor

example : IsLeast {x : ℝ | ∃ (n : ℕ) (_ : NeZero n), 1 < n ∧ n ≤ 256 ∧
    ∃ χ : DirichletCharacter ℂ n, x = (kernel (1 : DirichletCharacter ℂ 1) (1 / 2)).re -
      (kernel χ (1 / 2)).re} (1 / ((2 : ℝ) ^ 251 - 1)) := by
  apply prime_reference_min 251 256 (by decide +kernel) (by decide)
  intro q hq hb
  have test : ∀ k : Fin 257, (k : ℕ).Prime → (k : ℕ) ≤ 251 := by decide +kernel
  exact test ⟨q, by omega⟩ hq

example : IsLeast {e : ℕ | ∃ n m, Nonempty (Chain n m) ∧ e = Fintype.card (Edge n) ∧
    1 / (m : ℝ) = (kernel (1 : DirichletCharacter ℂ 1) (1 / 2)).re -
      (kernel (1 : DirichletCharacter ℂ 251) (1 / 2)).re} 1504 :=
  prime_chain_min 251 (by decide +kernel)

example {χ : DirichletCharacter ℂ 3} {ψ : DirichletCharacter ℂ 6} {r : ℝ}
    (hx : |(kernel χ (1 / 2)).re - r| < 1 / 7938)
    (hy : |(kernel ψ (1 / 2)).re - r| < 1 / 7938) :
    (∀ i : ℕ, χ i = ψ i) ∨ (∀ i : ℕ, χ i = conj (ψ i)) := by
  have h : Nat.lcm (2 ^ 3 - 1) (2 ^ 6 - 1) = 63 := by decide +kernel
  apply noisy_recovery (allowed_of_totient_dvd χ (by decide +kernel))
    (allowed_of_totient_dvd ψ (by decide +kernel)) (r := r)
  · rw [h]; norm_num; exact hx
  · rw [h]; norm_num; exact hy

#print axioms reading_coordinates
#print axioms gap_of_dvd
#print axioms reading_gap
#print axioms noisy_recovery
#print axioms capped_recovery
#print axioms le_principal_of_dvd
#print axioms prime_reference_min
#print axioms prime_chain_min
