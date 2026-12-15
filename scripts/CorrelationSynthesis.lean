/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-!
# Sampling controls for Mahler residues
-/

open Polynomial Set TDCSG.Continuation.Mahler TDCSG.Continuation.Mahler.Poles
open TDCSG.Continuation.Mahler.Poles.Stride

noncomputable section

namespace CorrelationSynthesis

theorem prime_base {b : ℕ} (hb : b.Prime) (d : ℕ) : Good b d := by
  rw [good_iff_factorization hb.two_le]
  exact fun q hq _ ↦ ⟨b, hb.factorization_self.symm ▸ hq.not_dvd_one⟩

/-- A common factor of base and stride is harmless at base two. -/
theorem even_dyadic (p : ℚ[X]) (hp : p.coeff 0 = 0) :
    chainTest 2 p = true ↔ Tests 2 2 0 p ((residual 2 p).support.card / 2 + 1) :=
  chainTest_iff_half (by decide) (by decide) (prime_base Nat.prime_two _) hp

/-- Even a stride coprime to the base can fail. -/
theorem coprime_blind : Nat.Coprime 64 9 ∧
    ∀ k : ℤ, ∃ p : ℚ[X], p.coeff 0 = 0 ∧ p.natDegree < 64 ∧ chainTest 64 p = false ∧
      ∀ j : ℤ, Removable (quotient 64 p) (mode 64 (k + 9 * j)) := by
  have hn : ¬Good 64 9 := fun h ↦ h 3 (by decide) (by decide) ⟨4, rfl⟩
  exact ⟨by decide, fun k ↦ by simpa using blind (by decide) hn k⟩

/-- At the same base, stride five separates all heads. -/
theorem five_separates : InjOn (fun n ↦ node 64 n ^ 5) {n | ¬64 ∣ n} := by
  rw [← good_iff_injOn (by decide) (by decide), good_iff_factorization (by decide)]
  intro q hq hqd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp hqd
  refine ⟨2, ?_⟩
  rw [show 64 = 2 ^ (6 : ℕ) by decide, Nat.factorization_pow, Finsupp.smul_apply,
    Nat.prime_two.factorization_self, smul_eq_mul]
  decide

/-- Degree at most 100 needs only 26 nonnegative samples at base two. -/
theorem dyadic_rank {ι : Type*} [Finite ι] (r : ι → ℚ[X]) (h : ∀ i, (r i).coeff 0 = 0)
    (hD : ∀ i, (r i).natDegree ≤ 100) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range fun i ↦
      modAlgebraic (weighted 2 (r i) (1 / 2)))) =
    Module.finrank ℚ (Submodule.span ℚ (Set.range fun i ↦ column 2 2 25 (r i))) :=
  finrank_weighted_eq_column (by decide) (by decide) (prime_base Nat.prime_two _) h hD
    (by decide) (by norm_num) (by simpa using isAlgebraic_algebraMap (A := ℝ) (1 / 2 : ℚ))

/-- Alternating signs on consecutive powers of two. -/
def alternating (N : ℕ) : ℚ[X] :=
  ∑ i ∈ Finset.range (2 * N), C ((-1 : ℚ) ^ i) * X ^ (2 ^ i : ℕ)

theorem support_alternating (N : ℕ) :
    (alternating N).support = (Finset.range (2 * N)).image (fun i ↦ 2 ^ i) := by
  ext n
  rw [mem_support_iff, alternating, finsetSum_coeff]
  by_cases hn : n ∈ (Finset.range (2 * N)).image (fun i ↦ 2 ^ i)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.sum_eq_single_of_mem i hi, coeff_C_mul_X_pow, ite_eq_left rfl]
    · exact iff_of_true (pow_ne_zero _ (by norm_num)) (Finset.mem_image.mpr ⟨_, hi, rfl⟩)
    · intro l _ hl
      rw [coeff_C_mul_X_pow, ite_eq_right]
      exact fun he ↦ hl ((pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective he.symm)
  · rw [Finset.sum_eq_zero]
    · simp [hn]
    · intro i hi
      rw [coeff_C_mul_X_pow, ite_eq_right]
      exact fun he ↦ hn (Finset.mem_image.mpr ⟨_, hi, he.symm⟩)

theorem alternating_fails {N : ℕ} (hN : 0 < N) :
    chainTest (2 ^ (2 * N)) (alternating N) = false := by
  have hb : 2 ≤ 2 ^ (2 * N) :=
    one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega : 2 * N ≠ 0)
  apply Bool.eq_false_iff.mpr
  intro h
  have hc := (chainTest_eq_true_iff hb).mp h 1 one_pos (Nat.not_dvd_of_pos_of_lt one_pos hb)
  unfold chainCoeff chainSumUpTo at hc
  rw [Finset.sum_eq_single_of_mem 0 (by simp), pow_zero, mul_one] at hc
  · apply mem_support_iff.mp _ hc
    rw [support_alternating]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), pow_zero _⟩
  · intro i _ hi
    rw [← notMem_support_iff, support_alternating, one_mul]
    intro hm
    obtain ⟨l, hl, he⟩ := Finset.mem_image.mp hm
    have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) (Finset.mem_range.mp hl)
    have hle : 2 ^ (2 * N) ≤ (2 ^ (2 * N)) ^ i := by
      simpa using Nat.pow_le_pow_right (by positivity : 0 < 2 ^ (2 * N)) (show 1 ≤ i by omega)
    exact hlt.not_ge (hle.trans_eq he.symm)

theorem alternating_blind {N : ℕ} (hN : 0 < N) :
    Tests (2 ^ (2 * N)) 1 0 (alternating N) N := by
  let b : ℕ := 2 ^ (2 * N)
  have hb : 2 ≤ b :=
    one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega : 2 * N ≠ 0)
  intro k hk
  rw [one_mul, zero_add, removable_iff hb]
  have hz : (-1 : ℂ) * term 2 (mode b k) ≠ 1 := by
    intro he
    by_cases hk₀ : k = 0
    · norm_num [hk₀, term, mode] at he
    have ht : node b (2 ^ (2 * k)) = node b 1 := by
      have hh := term_mode_add b 2 0 k
      rw [zero_add, show term 2 (mode b 0) = 1 by simp [term, mode], one_mul] at hh
      rw [node, term_pow, mul_comm 2 k, pow_mul, ← node, ← hh]
      rw [neg_one_mul, neg_eq_iff_eq_neg] at he
      rw [he, neg_one_sq]
      simp [node, term]
    have hl : 1 < 2 ^ (2 * k) := one_lt_pow₀ (by decide) (by omega)
    have hu : 2 ^ (2 * k) < b := Nat.pow_lt_pow_right (by decide) (by omega)
    have hi := (good_iff_injOn hb (show 0 < 1 by decide)).mp
      (fun _ hq hq1 ↦ (hq.not_dvd_one hq1).elim)
    exact hl.ne' (hi (Nat.not_dvd_of_pos_of_lt (by omega) hu)
      (Nat.not_dvd_of_pos_of_lt one_pos hb) (by simpa using ht))
  simp only [alternating, ← dirichletLinear_apply, map_sum]
  simp only [dirichletLinear_apply, dirichlet_C_mul_X_pow, term_pow, Rat.cast_pow, Rat.cast_neg,
    Rat.cast_one, ← mul_pow]
  rw [geom_sum_eq hz, mul_pow, ← term_pow, term_mode hb, pow_mul, neg_one_sq, one_pow,
    mul_one, sub_self, zero_div]

/-- With a bound of twice N surviving heads, N samples starting at zero do not suffice.
The same example works with a bound of twice N plus one. -/
theorem sharp_centered {N : ℕ} (hN : 0 < N) : ∃ b : ℕ, 2 ≤ b ∧ ∃ p : ℚ[X],
    p.coeff 0 = 0 ∧ (residual b p).support.card = 2 * N ∧ chainTest b p = false ∧
      Tests b 1 0 p N := by
  let b : ℕ := 2 ^ (2 * N)
  have hb : 2 ≤ b :=
    one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega : 2 * N ≠ 0)
  have hp : (alternating N).coeff 0 = 0 := by
    rw [← notMem_support_iff, support_alternating]
    simp
  refine ⟨b, hb, alternating N, hp, le_antisymm ?_ ?_, alternating_fails hN,
    alternating_blind hN⟩
  · apply (card_residual_le hb hp).trans
    rw [support_alternating]
    exact Finset.card_image_le.trans_eq (Finset.card_range _)
  · by_contra! hlt
    have hg : Good b 1 := fun _ hq hq1 ↦ (hq.not_dvd_one hq1).elim
    have he := (chainTest_iff_centered hb one_pos hg hp
      (show (residual b (alternating N)).support.card ≤ 2 * (N - 1) + 1 by omega)).mpr
      (by rw [Nat.sub_add_cancel hN]; exact alternating_blind hN)
    exact Bool.false_ne_true ((alternating_fails hN).symm.trans he)

end CorrelationSynthesis
