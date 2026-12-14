/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ThermalCoverSeries

/-!
# Residues of the rotated exponential kernel
-/

@[expose] public section

open Filter Topology Finset ZMod Metric
open scoped Real

namespace TDCSG.Continuation.ThermalCover

noncomputable section

variable {N : ℕ} [NeZero N] {x : ℂ}

theorem phase_pair (j k : ZMod N) :
    stdAddChar (-k) * stdAddChar j = 1 ↔ k = j := by
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_zero_eq_one (stdAddChar (N := N)),
    injective_stdAddChar.eq_iff]
  rw [add_comm, ← sub_eq_add_neg, sub_eq_zero, eq_comm]

private theorem radial_bose (j k : ZMod N) :
    Tendsto (fun z ↦ (1 - z) * bose (stdAddChar (-k)) (stdAddChar j * z))
      (𝓝[≠] (1 : ℂ)) (𝓝 (if k = j then 1 else 0)) := by
  split
  · subst k
    apply (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (α := ℂ) (x := 𝓝 1))).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm (show z ≠ 1 from hz))
    rw [bose, ← mul_assoc, (phase_pair j j).mpr rfl, one_mul, mul_div_cancel₀ _ h]
    rfl
  · rename_i h
    have hc : ContinuousAt (fun z ↦ (1 - z) * bose (stdAddChar (-k)) (stdAddChar j * z))
        (1 : ℂ) := by
      apply ContinuousAt.mul (by fun_prop)
      refine ContinuousAt.comp (f := fun z ↦ stdAddChar j * z)
        (g := bose (stdAddChar (-k))) ?_ (by fun_prop)
      rw [mul_one]
      exact (bose_analytic (mt (phase_pair j k).mp h)).continuousAt
    simpa using hc.continuousWithinAt (s := ({1} : Set ℂ)ᶜ) |>.tendsto

/-- The residue is read along a complex approach to the pole of a branch. -/
theorem radial (c : ZMod N → ℂ) (j : ZMod N) :
    Tendsto (fun z ↦ (1 - z) * kernel c (stdAddChar j * z))
      (𝓝[≠] (1 : ℂ)) (𝓝 (residue c j)) := by
  have h := tendsto_finsetSum univ fun k _ ↦
    (radial_bose j k).const_mul (residue c k)
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at h
  apply h.congr
  intro z
  rw [kernel, mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm ..

/-- The same residue in the exponential coordinate and the Dirichlet coordinate. -/
theorem exponential (c : ZMod N → ℂ) (j : ZMod N) :
    Tendsto (fun u ↦ u * kernel c (stdAddChar j * Complex.exp (-u)))
      (𝓝[≠] 0) (𝓝 (residue c j)) := by
  have hd : HasDerivAt (fun u ↦ Complex.exp (-u)) (-1) (0 : ℂ) := by
    simpa using (hasDerivAt_id' (0 : ℂ)).neg.cexp
  have he : Tendsto (fun u ↦ Complex.exp (-u)) (𝓝[≠] (0 : ℂ)) (𝓝[≠] 1) := by
    simpa using hd.tendsto_nhdsNE (by norm_num)
  have ht : Tendsto (fun u ↦ (u⁻¹ * (1 - Complex.exp (-u)))⁻¹)
      (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    simpa [smul_eq_mul, ← mul_neg, neg_sub] using
      hd.tendsto_slope_zero.neg.inv₀ (by norm_num)
  have hh := ht.mul ((radial c j).comp he)
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards [he.eventually self_mem_nhdsWithin] with u hu
  have h : 1 - Complex.exp (-u) ≠ 0 := sub_ne_zero.mpr
    (Ne.symm (show Complex.exp (-u) ≠ 1 from hu))
  simp only [Function.comp_apply, mul_inv_rev, inv_inv]
  field_simp

/-- The rotated residues alone recover the entire rational expression. -/
theorem reconstruct (c : ZMod N → ℂ) {r : ZMod N → ℂ}
    (h : ∀ j, Tendsto (fun u ↦ u * kernel c (stdAddChar j * Complex.exp (-u)))
      (𝓝[≠] 0) (𝓝 (r j))) :
    kernel c x = ∑ j, r j * bose (stdAddChar (-j)) x := by
  have hr : r = residue c := funext fun j ↦ tendsto_nhds_unique (h j) (exponential c j)
  rw [hr]
  rfl

end

end TDCSG.Continuation.ThermalCover
