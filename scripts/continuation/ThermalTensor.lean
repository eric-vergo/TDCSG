/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Continuation.ThermalTensor

/-!
# Downstream tests of thermal tensor order

Run `lake env lean scripts/continuation/ThermalTensor.lean`.
-/

open TDCSG.Continuation.ThermalTensor Polynomial

noncomputable section

private theorem first {m : ℕ} (hm : 1 < m) : Positive X m where
  degree := by simpa
  zero := by simp
  real := by intro j _; rw [coeff_X]; split <;> simp
  band := by
    constructor
    · intro j _
      rw [coeff_X]
      split <;> simp
    · intro j _ hj hj'
      obtain rfl : j = 1 := by omega
      simp

example : Bank 1 8 0 0 8 (signal X 8) ∧ ¬ Bank 1 8 0 0 7 (signal X 8) := by
  have h (d : ℕ) := plain_optimal (d := d) (first (m := 8) (by decide)) (by decide) (by decide)
    (a := 1) (b := 8) (by norm_num) (by norm_num)
  rw [h 8 (by decide), h 7 (by decide)]
  norm_num

example : Bank 1 8 (gain 1 1) (gain 1 8) 5 (signal X 8) ∧
    ¬ Bank 1 8 (gain 1 1) (gain 1 8) 4 (signal X 8) := by
  have h (d : ℕ) := disk_optimal (d := d) (first (m := 2 * 4) (by decide)) (by decide)
    (a := 1) (b := 8) (R := 1) (by norm_num) (by norm_num) (by norm_num)
  rw [h 5 (by decide), h 4 (by decide)]
  norm_num

example : ¬ Bank 1 24 (gain 1 1) (gain 1 24) 5 (signal X 8) := by
  rw [disk_optimal (first (m := 2 * 4) (by decide)) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide)]
  norm_num

private theorem hz : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩

example : ¬ ∃ d, Bank 1 16 0 0 d (signal X 8) := by
  have h := first (m := 8) (by decide)
  rw [feasible (by norm_num) (by norm_num) hz hz (by decide) (by decide)
    h.degree h.zero (by simp) (h.pole (by decide))]
  rintro ⟨j, k, _, ⟨i, rfl⟩, _, hk⟩
  have : 16 = 8 * (2 * i + 1) := by exact_mod_cast hk
  omega

-- A feasible noncanonical pair doubles the plain budget on this example.
example : Bank (1/2) 4 0 0 8 (signal X 4) ∧ ¬ Bank (1/2) 4 0 0 7 (signal X 4) := by
  have hq : X ^ 2 * (1 + X ^ (4 * 2)) = expand ℂ 2 X * (1 + X ^ (4 * 2 * 1)) := by simp
  have ht (d : ℕ) := reduced_gap (a := 1/2) (b := 4) (d := d) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    (by simp) hz hz hq
  rw [ht 7, ht 6]
  constructor
  · intro j hj hj'
    simp at hj
    omega
  · intro h
    have he := h 7 (by simp) (by decide)
    rw [Complex.ofReal_zero, frame_plain, add_comm, show 7 = 5 + 2 by decide, coeff_X_pow_mul] at he
    norm_num [coeff_X_add_one_pow] at he

-- A signed block cancels the plain degree-four coefficient.
example : Bank 1 4 0 0 3 (signal (X - X ^ 3) 4) ∧
    ¬ Bank 1 4 0 0 2 (signal (X - X ^ 3) 4) := by
  have h (d : ℕ) := reduced_gap (a := 1) (b := 4) (d := d) (h := 1) (m := 4)
    (n := 1) (p := X - X ^ 3) (q := X - X ^ 3) (by norm_num) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) (by compute_degree!) hz hz (by simp)
  simp only [Complex.ofReal_zero, mul_one] at h
  rw [h 2, h 1]
  constructor
  · intro j hj hj'
    simp at hj
    obtain rfl : j = 3 := by omega
    rw [frame_plain, show (X - X ^ 3) * (1 + X) ^ 2 =
      (X : ℂ[X]) + 2 * X ^ 2 - 2 * X ^ 4 - X ^ 5 by ring]
    norm_num [coeff_add, coeff_sub, coeff_X, coeff_X_pow]
  · intro hg
    have he := hg 2 (by simp) (by decide)
    rw [frame_plain, pow_one, show (X - X ^ 3) * (1 + X) =
      (X : ℂ[X]) + X ^ 2 - X ^ 3 - X ^ 4 by ring] at he
    norm_num [coeff_add, coeff_sub, coeff_X, coeff_X_pow] at he

-- Quarter-turn cancellation depends on the reverse gain.
example : Bank 1 4 (1/2) 0 2 (signal (X - C (1/2) * X ^ 3) 4) := by
  apply (reduced_gap (p := X - C (1/2) * X ^ 3) (h := 1) (m := 4) (n := 1) (d := 1)
    (q := X - C (1/2) * X ^ 3) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by compute_degree!)
    (by constructor <;> norm_num) hz (by simp)).mpr
  intro j hj hj'
  rw [degree_two (by norm_num : (((1/2 : ℝ) : ℂ)) ≠ 0)] at hj
  obtain rfl : j = 3 := by omega
  push_cast
  simp only [frame, pow_one]
  rw [show (X - C (1/2) * X ^ 3) * ((1 + X) * (1 + C (1/2) * X)) =
    (X : ℂ[X]) + (1 + C (1/2)) * X ^ 2 -
      (C (1/2) + C (1/2) ^ 2) * X ^ 4 - C (1/2) ^ 2 * X ^ 5 by ring]
  norm_num [coeff_add, coeff_sub, ← map_pow, coeff_X, add_mul, coeff_X_pow]

-- A single mark imposes no lower bound.
example (x : ℂ) : Reads {x} 0 0 8 0 (target X 8) := by
  apply (Reads.const (target X 8 x) 0).congr
  rintro y (rfl : y = x)
  rfl

example : entry (X - X ^ 3) 4 7 = 1 := by norm_num [entry, coeff_X, coeff_X_pow]

example (c : ℕ → ℂ) (hc : Function.Periodic c 5) :
    ¬ ∀ n : ℕ, 0 < n → entry (X - X ^ 3) 4 n = c n :=
  no_odd_period (by decide) (by decide) (by norm_num [entry, coeff_X_pow]) c hc

#print axioms physical
#print axioms quarter_ray
#print axioms hasSum_target
#print axioms no_odd_period
#print axioms reads_iff
#print axioms plain
#print axioms quarter
#print axioms Bank.rates
#print axioms feasible
#print axioms reduced_gap
#print axioms optimal_iff
#print axioms no_constant
#print axioms plain_optimal
#print axioms quarter_optimal
#print axioms disk_optimal

end
