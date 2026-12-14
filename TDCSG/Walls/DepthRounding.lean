/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ModelDensity
public import TDCSG.Physics.SingleSeed
import all TDCSG.Walls.StarCode
import Mathlib.Algebra.Ring.GeomSum

/-!
# Rounding in the two planes of the fivefold translation lattice

Twice a weight-zero label gives a displacement in the translation module.
Golden contraction trades physical tolerance against internal radius.
Swapping the planes then rounds an arbitrary pair of targets.
-/

@[expose] public section

open Set
open scoped goldenRatio ComplexConjugate

namespace TDCSG.Five.Label

open Cyc

local notation "E" => embed pointE
local notation "O" => Algebra.adjoin ℤ (Singleton.singleton zeta : Set ℂ)

/-- A weight-zero displacement is divisible by the chord vector in the cyclotomic ring. -/
theorem proj_eq_pointE_mul {a : Label} (ha : weight a = 0) :
    ∃ x ∈ O, proj a = E * x := by
  have hz : zeta ∈ O := Algebra.subset_adjoin (mem_singleton zeta)
  let f (i : Fin 5) := -(zeta ^ 4 * ∑ k ∈ Finset.range i.val, zeta ^ k)
  have hf (i : Fin 5) : f i ∈ O :=
    neg_mem (mul_mem (pow_mem hz _) (sum_mem fun _ _ ↦ pow_mem hz _))
  have he (i : Fin 5) : E * f i = dir i - 1 := by
    have hE : E = zeta * (1 - zeta) := by simp [embed, pointE]; ring
    have hu : zeta * zeta ^ 4 = 1 := by rw [← pow_succ', zeta_pow_five]
    rw [dir, ← geom_sum_mul, hE]
    unfold f
    linear_combination (zeta - 1) * (∑ k ∈ Finset.range i.val, zeta ^ k) * hu
  refine ⟨∑ i, (a i : ℂ) * f i, sum_mem fun i _ ↦ mul_mem (intCast_mem _ _) (hf i), ?_⟩
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm E, he, mul_sub, mul_one]
  rw [Finset.sum_sub_distrib, ← Int.cast_sum, ← weight_apply, ha, Int.cast_zero, sub_zero,
    proj_apply]

/-- Rounding without a physical cutoff. The constant is independent of target and budget. -/
theorem depth_rounding :
    ∃ D > (0 : ℝ), ∀ t : ℝ, 1 ≤ t → ∀ x : ℂ, ∃ a : Label, weight a = 0 ∧
      ‖x - 2 * proj a‖ ≤ D / t ∧ ‖2 * internal a‖ ≤ 2 * t := by
  obtain ⟨B, hB, h⟩ := relativelyDense_internalDisk zero_lt_one
  have hφ := Real.goldenRatio_pos
  refine ⟨2 * B * φ, by positivity, fun t ht x ↦ ?_⟩
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near ht Real.one_lt_goldenRatio
  let c := ((φ : ℂ) - 1) ^ k
  have hc : ‖c‖ = (φ ^ k)⁻¹ := by
    rw [show c = _ from rfl, norm_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr Real.one_lt_goldenRatio),
      ← inv_pow]
    congr 1
    exact eq_inv_of_mul_eq_one_left (by nlinarith [Real.goldenRatio_sq])
  have hne : 2 * c ≠ 0 := mul_ne_zero (by norm_num)
    (norm_ne_zero_iff.mp (hc.symm ▸ (by positivity : (φ ^ k)⁻¹ ≠ 0)))
  obtain ⟨_, ⟨a, ha, rfl, hi⟩, hp⟩ := h (x / (2 * c))
  refine ⟨goldenStep^[k] a, weight_goldenStep_iterate k ha, ?_, ?_⟩
  · rw [proj_goldenStep_iterate, ← mul_assoc]
    have he := mul_le_mul_of_nonneg_left hp (norm_nonneg (2 * c))
    rw [← norm_mul, mul_sub, mul_div_cancel₀ _ hne, norm_mul, Complex.norm_two, hc] at he
    refine he.trans ?_
    rw [pow_succ] at hk'
    have ht' : 0 < t := by linarith
    field_simp
    unfold Real.goldenRatio at hk' ⊢
    linarith
  · rw [norm_mul, Complex.norm_two, norm_internal_goldenStep_iterate]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (by positivity) hi.le).trans hk)
      (by norm_num)

private theorem interchange {a : Label} (ha : weight a = 0) :
    ∃ b : Label, weight b = 0 ∧ proj b = internal a ∧ internal b = conj (proj a) := by
  let b : Label := fun i ↦ a (doubleIndex.symm i)
  have hb (i : Fin 5) : b (doubleIndex i) = a i := by simp [b]
  have he (i : Fin 5) : dir (doubleIndex i) = dir i ^ 2 := by rw [sq, ← dir_add]; rfl
  refine ⟨b, (Equiv.sum_comp doubleIndex.symm a).trans ha, ?_, ?_⟩
  · change (∑ i, (b i : ℂ) * dir i) = ∑ i, (a i : ℂ) * dir i ^ 2
    exact (Fintype.sum_equiv doubleIndex _ _ fun i ↦ by rw [hb, he]).symm
  · change (∑ i, (b i : ℂ) * dir i ^ 2) = conj (proj a)
    rw [proj_apply, map_sum]
    symm
    refine Fintype.sum_equiv doubleIndex _ _ fun i ↦ ?_
    have h : doubleIndex (doubleIndex i) = -i := by fin_cases i <;> rfl
    rw [map_mul, map_intCast, hb, ← he, h]
    congr 1
    simpa using dir_mul_conj_dir i 0

/-- Arbitrarily small physical error and a fixed internal error suffice simultaneously. -/
theorem depth_rounding_pair {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ B > (0 : ℝ), ∀ x z : ℂ, ∃ a : Label, weight a = 0 ∧
      ‖x - 2 * proj a‖ ≤ ρ ∧ ‖z - 2 * internal a‖ ≤ B := by
  obtain ⟨D, _, h⟩ := depth_rounding
  let t := max 1 (D / (ρ / 2))
  have ht : 1 ≤ t := le_max_left ..
  have hd : D / t ≤ ρ / 2 := by
    rw [div_le_iff₀ (by linarith : 0 < t), mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (le_max_right ..)
  obtain ⟨B, hB, hh⟩ := relativelyDense_internalDisk (show 0 < ρ / 4 by positivity)
  refine ⟨2 * B, by positivity, fun x z ↦ ?_⟩
  obtain ⟨a, ha, hp, -⟩ := h t ht x
  let v := z - 2 * internal a
  obtain ⟨_, ⟨b, hb, rfl, hi⟩, hv⟩ := hh (conj v / 2)
  obtain ⟨c, hc, he, hf⟩ := interchange hb
  refine ⟨a + c, by rw [map_add, ha, hc, add_zero], ?_, ?_⟩
  · rw [map_add, he, mul_add, ← sub_sub]
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul, Complex.norm_two]
    linarith
  · rw [internal_add, hf, mul_add, ← sub_sub]
    have h' := mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 2)
    rw [← Complex.norm_two, ← norm_mul, mul_sub, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0),
      ← Complex.norm_conj, map_sub, starRingEnd_self_apply, map_mul, map_ofNat,
      Complex.norm_two] at h'
    exact h'

end TDCSG.Five.Label

end
