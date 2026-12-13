/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.MandatoryHeights
import TDCSG.CriticalRadius.HeightField
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Mandatory boundary heights of both signs

On any finite set of translated heights we may prescribe arbitrary velocities off the
normalized support and zero velocities on it. These values extend to a rational-linear
map vanishing on algebraic numbers. Moving every other boundary width inward forces
the support to meet both sides of zero.
-/

public section

namespace TDCSG.CriticalRadius

open Complex IntermediateField Set
open scoped Real

-- Factor the assigned values through the quotient by the algebraic reals, then extend
-- from the span of the finitely many classes to the whole quotient.
private theorem exists_map_of_relations
    {ι : Type*} [Fintype ι] (w v : ι → ℝ)
    (h : ∀ c : ι → ℚ, IsAlgebraic ℚ (∑ i, c i • w i) → ∑ i, c i • v i = 0) :
    ∃ D : ℝ →ₗ[ℚ] ℝ, (∀ x, IsAlgebraic ℚ x → D x = 0) ∧ ∀ i, D (w i) = v i := by
  classical
  let K := (algebraicClosure ℚ ℝ).toSubalgebra.toSubmodule
  let F := K.mkQ.comp (Fintype.linearCombination ℚ w)
  let G := Fintype.linearCombination ℚ v
  have hker : LinearMap.ker F ≤ LinearMap.ker G := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    apply h
    exact mem_algebraicClosure_iff.mp ((Submodule.Quotient.mk_eq_zero K).mp hc)
  let L := ((LinearMap.ker F).liftQ G hker).comp F.quotKerEquivRange.symm.toLinearMap
  obtain ⟨D, hD⟩ := L.exists_extend
  have hDF (c : ι → ℚ) : D (F c) = G c := by
    have he := DFunLike.congr_fun hD (⟨F c, LinearMap.mem_range_self F c⟩ : LinearMap.range F)
    simpa only [L, LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
      Submodule.liftQ_apply] using he
  refine ⟨D.comp K.mkQ, fun x hx ↦ ?_, fun i ↦ ?_⟩
  · rw [LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero K).mpr (mem_algebraicClosure_iff.mpr hx), map_zero]
  · simpa only [F, G, LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul]
      using hDF (Pi.single i 1)

/-- Velocities off the normalized support may be prescribed freely for any finite
family of positive widths in the same height class. -/
theorem IsNormalizedWidthSupport.exists_velocity
    {R Y : ℝ} {S T : Finset ℝ} {q : ℝ → ℚ} (hs : IsNormalizedWidthSupport R Y S q)
    (hR : 0 < R) (htr : ¬ IsAlgebraic ℚ R)
    (ht : ∀ z ∈ T, IsAlgebraic ℚ (z - Y)) (hp : ∀ z ∈ T, z ^ 2 < R ^ 2)
    (v : ℝ → ℝ) (hv : ∀ z ∈ S, v z = 0) :
    ∃ D : ℝ →ₗ[ℚ] ℝ, (∀ x, IsAlgebraic ℚ x → D x = 0) ∧
      ∀ z ∈ T, D (√(R ^ 2 - z ^ 2)) = v z := by
  let w (z : T) := √(R ^ 2 - (z : ℝ) ^ 2)
  have h (c : T → ℚ) (halg : IsAlgebraic ℚ (∑ i, c i • w i)) :
      ∑ i : T, c i • v i = 0 := by
    let g (z : ℝ) := if hz : z ∈ T then (c ⟨z, hz⟩ : ℝ) else 0
    have hg (z : T) : g z = (c z : ℝ) := dite_eq_left z.property
    have hga (z : ℝ) (hz : z ∈ T) : IsAlgebraic ℚ (g z) := by
      rw [hg ⟨z, hz⟩]
      exact isAlgebraic_ratCast ℚ _
    have hgval : IsAlgebraic ℚ (∑ z ∈ T, g z * √(R ^ 2 - z ^ 2)) := by
      rw [← Finset.sum_coe_sort]
      simpa only [hg, Rat.smul_def, w] using halg
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hz : (z : ℝ) ∈ S
    · rw [hv z hz, smul_zero]
    have hzero := hs.coeff_eq_zero_of_notMem hR htr ht hp hga hgval z.property hz
    rw [hg] at hzero
    rw [Rat.smul_def, hzero, zero_mul]
  obtain ⟨D, hD, hw⟩ := exists_map_of_relations w (fun z : T ↦ v z) h
  exact ⟨D, hD, fun z hz ↦ hw ⟨z, hz⟩⟩

variable {n : ℕ} (hn : n ≠ 0) {p V : ℂ} (hV : ‖V‖ = 1) {a c : ℕ → ℂ}
  (hinf : (range a).Infinite) (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
  (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
  (hstep : ∀ i, ∃ k : ℕ,
    exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
  (hf : (range fun i ↦ ((a i - p) / V).im).Finite)

include hn hV hinf hcenter hactive hstep hf

/-- In a critical parallel slice walk with transcendental radius, every normalized
width support in its height class contains a strictly positive and a strictly negative height. -/
theorem IsNormalizedWidthSupport.both_signs_of_parallel_slices
    {Y : ℝ} {S : Finset ℝ} {q : ℝ → ℚ} (hs : IsNormalizedWidthSupport (criticalRadius n) Y S q)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) (j : ℕ)
    (hY : IsAlgebraic ℚ (((a j - p) / V).im - Y)) :
    (∃ z ∈ S, 0 < z) ∧ ∃ z ∈ S, z < 0 := by
  let R := criticalRadius n
  have hR : 0 < criticalRadius n :=
    lt_of_le_of_ne (dist_nonneg.trans (hactive j)) (fun h ↦ htr (h ▸ isAlgebraic_zero))
  let T := {z ∈ boundarySliceHeights R p V a | z ^ 2 < R ^ 2}
  have hT : T.Finite := hf.subset fun _ hz ↦
    (boundarySliceHeights_subset_recurrentSliceHeights hz.1).exists
  have ht (z : ℝ) (hz : z ∈ hT.toFinset) : IsAlgebraic ℚ (z - Y) := by
    obtain ⟨i, rfl⟩ := (boundarySliceHeights_subset_recurrentSliceHeights
      (hT.mem_toFinset.mp hz).1).exists
    have hVa := isAlgebraic_direction_of_parallel_slices hn hV hinf hcenter hstep hf
    simpa only [sub_add_sub_cancel] using
      (isAlgebraic_sub_slice_heights hn (p := p) hVa hcenter hstep i j).add hY
  let v (z : ℝ) := if z ∈ S then (0 : ℝ) else -1
  obtain ⟨D, hD₀, hD⟩ := hs.exists_velocity hR htr ht
    (fun _ hz ↦ (hT.mem_toFinset.mp hz).2) v (fun z hz ↦ ite_eq_left hz)
  have hweak (z : ℝ) (hz : z ∈ boundarySliceHeights R p V a) (hp : z ^ 2 < R ^ 2) :
      D (√(R ^ 2 - z ^ 2)) ≤ 0 := by
    rw [hD z (hT.mem_toFinset.mpr ⟨hz, hp⟩)]
    unfold v
    split <;> simp
  have hsign (σ : ℝ) (hσ : σ ≠ 0) : ∃ z ∈ S, 0 < σ * z := by
    obtain ⟨z, hz, hzsq, hfix, hsσ⟩ :=
      exists_boundary_slice_of_weakInward hn hV hinf hcenter hactive hstep hf D hD₀ hweak σ
    rw [hD z (hT.mem_toFinset.mpr ⟨hz, hzsq⟩)] at hfix
    have hzS : z ∈ S := by
      by_contra hnS
      simp [v, hnS] at hfix
    have hz₀ : z ≠ 0 := by
      obtain ⟨i, rfl⟩ := (boundarySliceHeights_subset_recurrentSliceHeights hz).exists
      exact fun he ↦ htr ((isAlgebraic_criticalRadius_iff_isAlgebraic_slice_height
        hn hV hinf hcenter hactive hstep hf i).mpr (he ▸ isAlgebraic_zero))
    exact ⟨z, hzS, lt_of_le_of_ne hsσ (mul_ne_zero hσ hz₀).symm⟩
  exact ⟨by simpa using hsign 1 one_ne_zero,
    by simpa using hsign (-1) (neg_ne_zero.mpr one_ne_zero)⟩

/-- Two critical parallel slice walks whose reference heights differ algebraically
force algebraicity of the radius if all shared boundary heights have one weak sign. -/
theorem isAlgebraic_criticalRadius_of_one_sided_common_boundary
    {p' V' : ℂ} (hV' : ‖V'‖ = 1) {a' c' : ℕ → ℂ} (hinf' : (range a').Infinite)
    (hcenter' : ∀ i, c' i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive' : ∀ i, dist p' (a' i) ≤ criticalRadius n)
    (hstep' : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a' (i + 1) - a' i) = c' (i + 1) - c' i)
    (hf' : (range fun i ↦ ((a' i - p') / V').im).Finite)
    (j k : ℕ) (hY : IsAlgebraic ℚ (((a' k - p') / V').im - ((a j - p) / V).im))
    (hsep : (∀ z ∈ boundarySliceHeights (criticalRadius n) p V a,
      z ∈ boundarySliceHeights (criticalRadius n) p' V' a' → z ≤ 0) ∨
      (∀ z ∈ boundarySliceHeights (criticalRadius n) p V a,
      z ∈ boundarySliceHeights (criticalRadius n) p' V' a' → 0 ≤ z)) :
    IsAlgebraic ℚ (criticalRadius n) := by
  by_contra htr
  obtain ⟨S, q, _, hs, hb, hball⟩ :=
    exists_mandatory_heights_of_parallel_slices hn hV hinf hcenter hactive hstep hf htr j
  have hb' := hball hV' hinf' hcenter' hactive' hstep' hf' k hY
  obtain ⟨⟨x, hx, hxpos⟩, ⟨z, hz, hzneg⟩⟩ :=
    IsNormalizedWidthSupport.both_signs_of_parallel_slices
      hn hV' hinf' hcenter' hactive' hstep' hf' hs htr k hY
  rcases hsep with h | h
  · exact hxpos.not_ge (h x (hb x hx) (hb' x hx))
  · exact hzneg.not_ge (h z (hb z hz) (hb' z hz))

end TDCSG.CriticalRadius
