/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ReflectionCostTest
import Mathlib.Tactic

/-!
# Sharp decoupling cost of the reflected nine-row cell
-/

@[expose] public noncomputable section

open Finset Matrix
open scoped Matrix ComplexConjugate ComplexOrder Kronecker

namespace TDCSG.Physics.ReflectionCost

open SurplusMemory SurplusMemory.MemoryTail

variable {K : ℕ} {p : ℝ}

/-- Eigenvalues in the order used for the attaining code. -/
def parity (i : Fin K) : ℝ := if i.val < 5 then 1 else -1

/-- The doubled middle row needs half weight on each occurrence. -/
def scale (i : Fin 9) : ℂ := if i = 4 then 1 / 2 else pairWeight

/-- The two terms coincide on the middle row. -/
def column (x i : Fin 9) : ℂ :=
  (if i = x then scale i else 0) +
    (if i.rev = x then (parity i : ℂ) * scale i else 0)

private theorem column_rev (x i : Fin 9) :
    column x.rev i = column x i * parity i := by
  simp only [column, ← Fin.rev_eq_iff (i := i) (j := x), Fin.rev_inj]
  simp only [parity]
  split_ifs <;> push_cast <;> ring

private theorem column_gram (i j : Fin 9) :
    ∑ x, star (column x i) * column x j = if i = j then 1 else 0 := by
  have h : ∑ x, star (column x i) * column x j =
      conj (scale i) * column i j + conj ((parity i : ℂ) * scale i) * column i.rev j := by
    unfold column
    simp only [star_add, Complex.star_def, apply_ite (conj : ℂ →+* ℂ), map_zero,
      add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [h, column_rev]
  by_cases hij : i = j
  · subst j
    by_cases hi : i = 4
    · subst i
      norm_num [column, scale, parity, map_ofNat, show (4 : Fin 9).rev = 4 by decide]
    · have hr : i.rev ≠ i := (by decide : ∀ i : Fin 9, i ≠ 4 → i.rev ≠ i) i hi
      simp only [column, scale, hr, hi, parity, ↓reduceIte]
      split_ifs <;> norm_num [pairWeight_square]
  · by_cases hr : j.rev = i
    · have ho : parity j = -parity i := by
        have ht := (by decide : ∀ i j : Fin 9, i ≠ j → j.rev = i →
          (j.val < 5 ↔ ¬i.val < 5)) i j hij hr
        simp only [parity, ht]
        split_ifs <;> simp_all
      rw [ite_eq_right hij, ho]
      simp only [parity]
      split_ifs <;> simp
    · simp [column, hij, Ne.symm hij, hr]

/-- Take symmetric columns first, then antisymmetric ones. -/
def encoder (hK : K ≤ 9) : Matrix (Fin 9) (Fin K) ℂ :=
  of fun x i ↦ column x (Fin.castLE hK i)

theorem encoder_gram (hK : K ≤ 9) : (encoder hK)ᴴ * encoder hK = 1 := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, encoder, of_apply, column_gram,
    Fin.castLE_inj, Matrix.one_apply]

theorem encoder_compression (hK : K ≤ 9) :
    compression (encoder hK) = diagonal (fun i ↦ (parity i : ℂ)) := by
  have h : J * encoder hK = encoder hK * diagonal (fun i ↦ (parity i : ℂ)) := by
    ext x i
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [J, RouteOverlap.write_apply, Fin.rev_eq_iff, ite_mul, zero_mul, one_mul,
      sum_ite_eq', mem_univ, ↓reduceIte, encoder, of_apply, column_rev]
    rfl
  rw [compression, Matrix.mul_assoc, h, ← Matrix.mul_assoc, encoder_gram, Matrix.one_mul,
    diagonal_transpose]

private theorem parity_sum (q : ℝ) (hq : 0 ≤ q) :
    ∑ i : Fin K, 2 * |q * (parity i - 1)| = 4 * q * (↑(K - 5 : ℕ) : ℝ) := by
  have h : (univ.filter fun i : Fin K ↦ ¬i.val < 5).card = K - 5 := by
    have ht := card_filter_add_card_filter_not (s := (univ : Finset (Fin K)))
      (p := fun i ↦ i.val < 5)
    rw [card_univ, Fintype.card_fin, Fin.card_filter_val_lt] at ht
    omega
  calc
    _ = ∑ _i ∈ univ.filter (fun i : Fin K ↦ ¬i.val < 5), 4 * q := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i.val < 5
      · simp [parity, hi]
      · simp only [parity, hi, ↓reduceIte, abs_mul, abs_of_nonneg hq]
        norm_num
        ring
    _ = _ := by rw [sum_const, h, nsmul_eq_mul, mul_comm]

variable [NeZero K]

omit [NeZero K] in
/-- The composed physical dilation is normalized on every logical matrix unit. -/
theorem encoded_gram (hp : 0 ≤ p) (hp' : p ≤ 1) (V : Matrix (Fin 9) (Fin K) ℂ)
    (hV : Vᴴ * V = 1) : (route p * V)ᴴ * (route p * V) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (route p)ᴴ, route_gram hp hp',
    Matrix.one_mul, hV]

/-- The bound holds even for a positive target of arbitrary mass. -/
theorem lower (hp : 0 ≤ p) (V : Matrix (Fin 9) (Fin K) ℂ) (hV : Vᴴ * V = 1)
    {σ : Matrix Bool Bool ℂ} (hσ : σ.PosSemidef) :
    4 * Real.sqrt (p * (1 - p)) * (↑(K - 5 : ℕ) : ℝ) / K ≤ cost p V hσ := by
  let q := Real.sqrt (p * (1 - p)) / K
  have hq : 0 ≤ q := by unfold q; positivity
  unfold cost
  refine le_trans (le_of_eq ?_) (test_bound (compression_hermitian V)
    (compression_rank V hV) _ hq _ (difference V hV hp σ))
  unfold q
  ring

/-- The symmetric-first code and the pure symmetric route attain the bound. -/
theorem attain (hp : 0 ≤ p) (hK : K ≤ 9) :
    cost p (encoder hK) (pureRoute_posSemidef p) =
      4 * Real.sqrt (p * (1 - p)) * (↑(K - 5 : ℕ) : ℝ) / K := by
  let q := Real.sqrt (p * (1 - p)) / K
  have hq : 0 ≤ q := by unfold q; positivity
  unfold cost
  rw [test_exact parity q _ (by
    rw [difference _ (encoder_gram hK) hp, encoder_compression, sub_self, smul_zero,
      zero_kronecker, zero_add]), parity_sum q hq]
  unfold q
  ring

/-- Sharp unhalved trace norm for the maximally entangled input, over all
isometries into the nine-row cell and all complex route density matrices. -/
theorem minimum (hp : 0 ≤ p) (hp' : p ≤ 1) (hK : K ≤ 9) :
    IsLeast {c | ∃ V : Matrix (Fin 9) (Fin K) ℂ, Vᴴ * V = 1 ∧
      ∃ (σ : Matrix Bool Bool ℂ) (hσ : σ.PosSemidef), σ.trace = 1 ∧ cost p V hσ = c}
      (4 * Real.sqrt (p * (1 - p)) * (↑(K - 5 : ℕ) : ℝ) / K) := by
  refine ⟨⟨encoder hK, encoder_gram hK, pureRoute p, pureRoute_posSemidef p,
    trace_pureRoute hp hp', attain hp hK⟩, ?_⟩
  rintro _ ⟨V, hV, σ, hσ, _, rfl⟩
  exact lower hp V hV hσ

/-- Both routes having positive probability is essential for a strict loss. -/
theorem zero_iff (hp : 0 < p) (hp' : p < 1) (hK : K ≤ 9) :
    (∃ V : Matrix (Fin 9) (Fin K) ℂ, Vᴴ * V = 1 ∧
      ∃ (σ : Matrix Bool Bool ℂ) (hσ : σ.PosSemidef), σ.trace = 1 ∧ cost p V hσ = 0) ↔
    K ≤ 5 := by
  constructor
  · rintro ⟨V, hV, σ, hσ, _, he⟩
    by_contra! hk
    have ht : 0 < K - 5 := by omega
    have ht' := sub_pos.mpr hp'
    have h := lower hp.le V hV hσ
    rw [he] at h
    exact (not_lt.mpr h) (by positivity)
  · intro hk
    refine ⟨encoder hK, encoder_gram hK, pureRoute p, pureRoute_posSemidef p,
      trace_pureRoute hp.le hp'.le, ?_⟩
    rw [attain hp.le, Nat.sub_eq_zero_of_le hk]
    simp

end TDCSG.Physics.ReflectionCost
