/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.RecordRadius
import Mathlib.Tactic.FieldSimp

/-!
# Optimal worst-input recovery for phase records

A random diagonal unitary has phases `χ j i`, with error label `j` of probability
`q j` and logical input letter `i`. Equivalently the pure erased record for letter
`i` has coordinates `√(q j) χ j i`. Orthogonal columns of the phase table give a
tight uniform reference test. Inverting the heaviest phase attains the bound.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace TDCSG.Physics.RecordRadius

variable {ι J H : Type*} [Fintype ι] [Fintype J] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Correct-output fidelity for the diagonal purification with probabilities `p`. -/
def phaseFidelity (χ : J → ι → ℂ) (q : J → ℝ) (v : ι → H) (p : ι → ℝ) : ℝ :=
  ∑ j, q j * ‖∑ i, p i • (χ j i • v i)‖ ^ 2

/-- Vector-valued Parseval identity with unnormalized phases. -/
theorem phase_parseval (χ : J → ι → ℂ)
    (hc : ∀ i k, ∑ j, conj (χ j i) * χ j k = if i = k then (Fintype.card ι : ℂ) else 0)
    (v : ι → H) :
    ∑ j, ‖∑ i, χ j i • v i‖ ^ 2 = (Fintype.card ι : ℝ) * ∑ i, ‖v i‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hn (x : H) : (‖x‖ : ℂ) ^ 2 = ⟪x, x⟫_ℂ := (inner_self_eq_norm_sq_to_K x).symm
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_pow, hn, sum_inner]
  simp only [inner_sum,
    inner_smul_left]
  simp only [inner_smul_right]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul]
  simp_rw [hc]
  simp

private theorem uniform_upper [Nonempty ι] (χ : J → ι → ℂ) (q : J → ℝ) (a : J)
    (hc : ∀ i k, ∑ j, conj (χ j i) * χ j k = if i = k then (Fintype.card ι : ℂ) else 0)
    (ha : 0 ≤ q a) (hm : ∀ j, q j ≤ q a) (v : ι → H) (hv : ∀ i, ‖v i‖ ≤ 1) :
    phaseFidelity χ q v (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) ≤ q a := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ i, ‖v i‖ ^ 2 ≤ (Fintype.card ι : ℝ) := by
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hv i) 2)
  unfold phaseFidelity
  simp only [← Finset.smul_sum, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn, mul_pow]
  calc
    _ ≤ ∑ j, q a * ((Fintype.card ι : ℝ)⁻¹ ^ 2 * ‖∑ i, χ j i • v i‖ ^ 2) := by
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hm j) (by positivity)
    _ = q a * ((Fintype.card ι : ℝ)⁻¹ ^ 2 * (Fintype.card ι * ∑ i, ‖v i‖ ^ 2)) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, phase_parseval χ hc]
    _ ≤ q a * ((Fintype.card ι : ℝ)⁻¹ ^ 2 * (Fintype.card ι * (Fintype.card ι : ℝ))) := by
      gcongr
    _ = q a := by field_simp

/-- The optimal guaranteed squared fidelity over correct-output contractions is the
largest phase probability. The witness is the inverse phase with a fixed unit tag. -/
theorem phase_optimal [Nonempty ι] (χ : J → ι → ℂ) (q : J → ℝ) (a : J) {e : H}
    (hχ : ∀ j i, ‖χ j i‖ = 1)
    (hc : ∀ i k, ∑ j, conj (χ j i) * χ j k = if i = k then (Fintype.card ι : ℂ) else 0)
    (hq : ∀ j, 0 ≤ q j) (hm : ∀ j, q j ≤ q a) (he : ‖e‖ = 1) :
    IsGreatest {s : ℝ | ∃ v : ι → H, (∀ i, ‖v i‖ ≤ 1) ∧
      ∀ p : ι → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → s ≤ phaseFidelity χ q v p} (q a) := by
  constructor
  · refine ⟨fun i ↦ conj (χ a i) • e, fun i ↦ by simp [norm_smul, hχ, he], ?_⟩
    intro p _ hp
    unfold phaseFidelity
    refine le_trans ?_ (Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (hq j) (sq_nonneg _)) (Finset.mem_univ a))
    simp only [smul_smul, Complex.mul_conj', hχ, Complex.ofReal_one, one_pow, one_smul]
    rw [← Finset.sum_smul, hp, one_smul, he]
    simp
  · rintro s ⟨v, hv, h⟩
    have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact (h _ (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
      (by simp [nsmul_eq_mul, hn])).trans (uniform_upper χ q a hc (hq a) hm v hv)

/-- With every pair available and independent phase errors, a fully joint decoder
cannot improve on applying the two inverse phases separately. -/
theorem phase_product {κ L : Type*} [Fintype κ] [Fintype L] [DecidableEq κ]
    [Nonempty ι] [Nonempty κ]
    (χ : J → ι → ℂ) (ψ : L → κ → ℂ) (q : J → ℝ) (w : L → ℝ) (a : J) (b : L) {e : H}
    (hχ : ∀ j i, ‖χ j i‖ = 1) (hψ : ∀ j i, ‖ψ j i‖ = 1)
    (hc : ∀ i k, ∑ j, conj (χ j i) * χ j k = if i = k then (Fintype.card ι : ℂ) else 0)
    (hd : ∀ i k, ∑ j, conj (ψ j i) * ψ j k = if i = k then (Fintype.card κ : ℂ) else 0)
    (hq : ∀ j, 0 ≤ q j) (hw : ∀ j, 0 ≤ w j)
    (ha : ∀ j, q j ≤ q a) (hb : ∀ j, w j ≤ w b) (he : ‖e‖ = 1) :
    IsGreatest {s : ℝ | ∃ v : ι × κ → H, (∀ i, ‖v i‖ ≤ 1) ∧
      ∀ p : ι × κ → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
        s ≤ phaseFidelity (fun (j : J × L) i ↦ χ j.1 i.1 * ψ j.2 i.2)
          (fun j ↦ q j.1 * w j.2) v p} (q a * w b) := by
  refine phase_optimal _ _ (a, b) (fun j i ↦ by simp [hχ, hψ]) ?_
    (fun j ↦ mul_nonneg (hq _) (hw _))
    (fun j ↦ mul_le_mul (ha _) (hb _) (hw _) (hq _)) he
  rintro ⟨i, k⟩ ⟨i', k'⟩
  rw [Fintype.sum_prod_type]
  calc
    _ = (∑ j, conj (χ j i) * χ j i') * ∑ l, conj (ψ l k) * ψ l k' := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by simp only [map_mul]; ring
    _ = _ := by
      rw [hc, hd]
      by_cases hi : i = i' <;> by_cases hk : k = k' <;>
        simp [hi, hk, Fintype.card_prod]

end TDCSG.Physics.RecordRadius
