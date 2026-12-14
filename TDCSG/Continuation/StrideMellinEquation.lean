/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.StrideMellinResidue
public import TDCSG.Continuation.StrideMellinGlue

/-!
# Entire equations from ordinary limits

The common function is obtained by finite differences of periodic rows.
No comparison with a pre-existing Dirichlet continuation is needed.
-/

@[expose] public section

noncomputable section

open Complex Filter Set
open scoped Real Topology

namespace TDCSG.Continuation.StrideMellin

open CotangentSpectrum ThermalCover

variable {N : ℕ} [NeZero N] {s : ℂ}

/-- A nonprincipal character has an entire periodic continuation. -/
theorem analytic_character (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (s : ℂ) :
    AnalyticAt ℂ (series χ) s :=
  PeriodicSeries.analyticAt_extension (NeZero.pos N) (periodic _) (.inl (by
    rw [mean_eq, MulChar.sum_eq_zero_of_ne_one hχ, zero_div]))

/-- The ordinary limit agrees on its full half-plane with the finite-difference continuation. -/
theorem ordinary_eq_series (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hs : 0 < s.re) :
    ordinaryL χ s = series χ s := by
  have hc := (convex_halfSpace_re_gt 0).isPreconnected
  refine (ordinaryL_analyticOn χ hχ).eqOn_of_preconnected_of_eventuallyEq
    (fun z _ ↦ analytic_character χ hχ z) hc (z₀ := 2) (by norm_num) ?_ hs
  have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 2 :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  filter_upwards [hV] with z hz
  exact tendsto_nhds_unique (ordinary_dirichlet_limit χ hχ (zero_lt_one.trans hz))
    (hasSum_series χ hz).tendsto_sum_nat

/-- Direct gluing agrees everywhere with the finite-difference construction. -/
theorem glued_eq_series (χ : DirichletCharacter ℂ N) (hN : 1 < N) (hχ : χ.IsPrimitive) :
    glued χ = series χ := by
  have hg : AnalyticOnNhd ℂ (glued χ) univ := fun z _ ↦ (glued_entire χ hN hχ).analyticAt z
  have hn := primitive_ne_one hN hχ
  refine hg.eq_of_eventuallyEq (fun z _ ↦ analytic_character χ hn z) (z₀ := 1) ?_
  have hpos : {z : ℂ | 0 < z.re} ∈ 𝓝 1 :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  filter_upwards [hpos] with z hz
  rw [glued, ite_eq_left hz, ordinary_eq_series χ hn hz]

open scoped Classical in
/-- The cleared spin functional equation for both parities on the entire plane. -/
theorem entire_equation (χ : DirichletCharacter ℂ N) (hN : 1 < N) (hχ : χ.IsPrimitive) (s : ℂ) :
    parityFactor χ s *
        (residue χ (-1) * (decay N : ℂ)⁻¹ ^ s * series (χ⁻¹ : DirichletCharacter ℂ N) s) =
      (if χ.Even then 1 else -I) * series χ (1 - s) / Gamma s := by
  have hn := primitive_ne_one hN hχ
  have hi := primitive_ne_one hN hχ.inv
  let b := if χ.Even then (1 : ℂ) else -I
  let F (z : ℂ) := parityFactor χ z *
    (residue χ (-1) * (decay N : ℂ)⁻¹ ^ z * series (χ⁻¹ : DirichletCharacter ℂ N) z)
  let G (z : ℂ) := b * series χ (1 - z) / Gamma z
  have hp := parity_differentiable χ
  have hd : Differentiable ℂ (fun z : ℂ ↦ (decay N : ℂ)⁻¹ ^ z) :=
    fun _ ↦ differentiableAt_id.const_cpow
      (.inl (inv_ne_zero (ofReal_ne_zero.mpr (decay_pos N).ne')))
  have hf : AnalyticOnNhd ℂ F univ := fun z _ ↦
    (hp.analyticAt z).mul ((analyticAt_const.mul (hd.analyticAt z)).mul
      (analytic_character _ hi z))
  have hg : AnalyticOnNhd ℂ G univ := by
    simp only [G, div_eq_mul_inv]
    exact fun z _ ↦ (analyticAt_const.mul ((analytic_character χ hn (1 - z)).comp
      (analyticAt_const.sub analyticAt_id))).mul (differentiable_one_div_Gamma.analyticAt z)
  have he : F =ᶠ[𝓝 (1 : ℂ)] G := by
    have hpos : {z : ℂ | 0 < z.re} ∈ 𝓝 1 :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
    filter_upwards [hpos] with z hz
    have ht : (1 - z).re < 1 := by simpa only [sub_re, one_re, sub_lt_self_iff] using hz
    have hr : series χ (1 - z) = reflected χ (1 - z) := by
      rw [← glued_eq_series χ hN hχ, glued_left χ hN hχ ht]
    have hb : b ≠ 0 := by unfold b; split <;> simp
    have hΓ := Gamma_ne_zero_of_re_pos hz
    unfold F G
    rw [hr, reflected, sub_sub_cancel, ordinary_eq_series _ hi hz,
      show (if χ.Even then (1 : ℂ) else -I) = b from rfl, mul_div_cancel₀ _ hb]
    field_simp
  exact congrFun (hf.eq_of_eventuallyEq hg he) s

end TDCSG.Continuation.StrideMellin
