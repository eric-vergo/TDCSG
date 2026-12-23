/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Tensor.LaminarSparse

/-!
# Downstream examples at modulus two

Run `lake env lean scripts/tensor/LaminarSparse.lean` after building
`TDCSG.Tensor.LaminarSparse`.
-/

namespace TDCSG.Tensor.Laminar.Sparse

open Finset

private abbrev N : ℕ := 2 ^ 28

/-- All three ranks on one term, with error one quarter and six fractional bits. -/
theorem quarter (T : Fin 2 → Addr N → ℂ) (E : Addr N → ℂ)
    (he : ∀ a, ∃ z : ℤ, (target (n := N) - (∑ j, T j) - E) a = 2 * (z : ℂ))
    (hg : ∀ a, ∃ z : ℤ, (2 : ℂ) ^ 6 * E a = z)
    (hm : mass E ≤ (1 / 4 : ℝ) ^ 2 * mass (target (n := N))) :
    ∃ j, ∀ i : Fin 3, 61440 ≤ (flatten (T j) {i}).rank := by
  obtain ⟨j, hj⟩ := relative T 6 E he hg hm (p := 1 / 512)
    (by norm_num [Set.mem_Icc]) (by norm_num)
  refine ⟨j, fun i ↦ ?_⟩
  specialize hj i
  norm_num [N] at hj
  exact_mod_cast (show (61440 : ℝ) ≤ (flatten (T j) {i}).rank by linarith)

/-- When the noise is small enough, take every symbol. -/
theorem no_thinning (T : Fin 2 → Addr N → ℂ) (E : Addr N → ℂ)
    (he : ∀ a, ∃ z : ℤ, (target (n := N) - (∑ j, T j) - E) a = 2 * (z : ℂ))
    (hg : ∀ a, ∃ z : ℤ, (2 : ℂ) ^ 4 * E a = z)
    (hm : mass E ≤ (1 / 256 : ℝ) ^ 2 * mass (target (n := N))) :
    ∃ j, ∀ i : Fin 3, 17045651456 ≤ (flatten (T j) {i}).rank := by
  obtain ⟨j, hj⟩ := simultaneous T 4 E he hg (s := 1) (p := 1 / 65536) (u := 256)
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc]) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨j, fun i ↦ ?_⟩
  specialize hj i
  rw [mass_target] at hm
  norm_num [N] at hj hm
  exact_mod_cast (show (17045651456 : ℝ) ≤ (flatten (T j) {i}).rank by linarith)

/-- A nonzero error on every target entry and an unbounded even residual. -/
example (n : ℕ) (z : Addr n → ℤ) (hn : 4 ≤ n) :
    let E := fun a : Addr n ↦ target a / 2
    let T := fun a : Addr n ↦ E a - 2 * (z a : ℂ)
    ∀ i : Fin 3, (Real.sqrt ((n : ℝ) / 48)) ^ 3 * (3 / 8) ≤
      ((flatten T {i}).rank : ℝ) := by
  intro E T
  have he (a : Addr n) : ∃ k : ℤ,
      (target (n := n) - (∑ _ : Unit, T) - E) a = 2 * (k : ℂ) := by
    refine ⟨z a, ?_⟩
    simp [E, T]
    ring
  have hg (a) : ∃ k : ℤ, (2 : ℂ) ^ 1 * E a = k := by
    classical
    by_cases ha : a ∈ Set.range triangle
    · exact ⟨1, by unfold E target; rw [ite_eq_left ha]; norm_num⟩
    · exact ⟨0, by unfold E target; rw [ite_eq_right ha]; norm_num⟩
  have hm : mass E ≤ (1 / 2 : ℝ) ^ 2 * mass (target (n := n)) := by
    unfold mass
    rw [mul_sum]
    apply sum_le_sum
    intro a _
    simp only [E, norm_div, Complex.norm_ofNat]
    exact le_of_eq (by ring)
  obtain ⟨_, h⟩ := sqrt_bound (fun _ : Unit ↦ T) 1 E he hg hm (by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    norm_num
    linarith)
  intro i
  specialize h i
  norm_num at h
  rw [Real.sqrt_div (by positivity)]
  convert h using 1
  ring

#print axioms clean_bound
#print axioms assigned
#print axioms simultaneous
#print axioms sqrt_bound
#print axioms quarter
#print axioms no_thinning

end TDCSG.Tensor.Laminar.Sparse
