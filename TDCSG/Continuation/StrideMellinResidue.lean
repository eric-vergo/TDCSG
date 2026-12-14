/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.StrideMellinMatrix
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The residue distinguishes the two stride extensions

The residue is the average of the matrices. Unit symmetry forces its image
into the constant line. The maximal and zero extensions differ in the
normalization on that line.
-/

@[expose] public section

noncomputable section

open Filter Finset Module
open scoped Topology

namespace TDCSG.Continuation.StrideMellin

open StableStride

variable {N : ℕ} [NeZero N] {B : ZMod N →* End ℂ (Space (ZMod N))}

/-- The arithmetic mean agrees with the average over the complete residue ring. -/
theorem mean_eq (a : ZMod N → ℂ) :
    PeriodicSeries.mean N (fun n ↦ a n) = (∑ j, a j) / N := by
  unfold PeriodicSeries.mean
  congr 1
  refine sum_bij (fun n _ ↦ (n : ZMod N)) (fun _ _ ↦ mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro n hn m hm he
    simpa [ZMod.val_natCast_of_lt (mem_range.mp hn), ZMod.val_natCast_of_lt (mem_range.mp hm)]
      using congrArg ZMod.val he
  exact fun j _ ↦ ⟨j.val, mem_range.mpr j.val_lt, ZMod.natCast_zmod_val j⟩

/-- Punctured complex limit of the continued series. -/
theorem series_residue (a : ZMod N → ℂ) :
    Tendsto (fun s ↦ (s - 1) * series a s) (𝓝[≠] 1) (𝓝 ((∑ j, a j) / N)) := by
  rw [← mean_eq]
  refine (PeriodicSeries.tendsto_residue (NeZero.pos N) (periodic a)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [series, PeriodicSeries.extension_eq_quotient (NeZero.pos N) (periodic a) hs]

/-- Nonprincipal lines have no pole in any extension. -/
theorem eigen_sum_zero (h : Extends B) {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    ∑ j, h.eigen χ j = 0 := by
  obtain ⟨u, hu⟩ := MulChar.ne_one_iff.mp hχ
  refine eq_zero_of_mul_eq_self_left hu ?_
  rw [← h.eigen_unit]
  simpa only [mul_sum, ← map_mul] using u.mulLeft_bijective.sum_comp (h.eigen χ)

/-- Entire continuation of each nonprincipal line by finite differences. -/
theorem analytic_eigen (h : Extends B) {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (s : ℂ) :
    AnalyticAt ℂ (series (h.eigen χ)) s :=
  PeriodicSeries.analyticAt_extension (NeZero.pos N) (periodic _) (.inl (by
    rw [mean_eq, eigen_sum_zero h hχ, zero_div]))

/-- At maximal rank the principal eigenvalue is one even at zero. -/
theorem principal (j : ZMod N) : (action_extends (ZMod N)).eigen 1 j = 1 := by
  change action (ZMod N) j (wave 1) 1 = _
  rw [action_wave, coefficient_of_lift _ (fun u _ ↦ MulChar.one_apply_coe u) _ (lift_spec j)]
  simp [wave]

/-- The complete matrix sum is concentrated on the constant projection. -/
theorem sum_operators (h : Extends B) :
    ∑ j, B j = (∑ j, h.eigen 1 j) • action (ZMod N) 0 := by
  apply LinearMap.ext_on_range (span_wave _)
  intro χ
  have he (n : ZMod N) : B n (wave χ) = h.eigen χ n • wave χ := h.diagonal χ n
  have ha : action (ZMod N) 0 (wave χ) =
      (action_extends (ZMod N)).eigen χ 0 • wave χ := (action_extends _).diagonal χ 0
  simp only [LinearMap.sum_apply, he, ← sum_smul, LinearMap.smul_apply, ha]
  by_cases hχ : χ = 1
  · subst χ
    rw [principal, one_smul]
  obtain ⟨u, hu⟩ := MulChar.ne_one_iff.mp hχ
  have hz : (action_extends (ZMod N)).eigen χ 0 = 0 := by
    apply eq_zero_of_mul_eq_self_left hu
    rw [← (action_extends _).eigen_unit, ← map_mul, mul_zero]
  rw [eigen_sum_zero h hχ, hz, zero_smul, smul_zero]

/-- General residue formula for the operator assembled from residue-class continuations. -/
theorem matrix_residue (h : Extends B) (v : Space (ZMod N)) (x : (ZMod N)ˣ) :
    Tendsto (fun s ↦ (s - 1) * matrixSeries B s v x) (𝓝[≠] 1)
      (𝓝 (((∑ j, h.eigen 1 j) / N) * action (ZMod N) 0 v x)) := by
  have he := congrArg (fun T : End ℂ (Space (ZMod N)) ↦ T v x) (sum_operators h)
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul] at he
  have ht := tendsto_finsetSum univ fun j _ ↦
    (series_residue (fun i ↦ if i = j then 1 else 0)).mul_const (B j v x)
  simp only [sum_ite_eq', mem_univ, ↓reduceIte, ← mul_sum, he] at ht
  simp only [matrixSeries, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_sum, ← mul_assoc]
  convert ht using 2
  ring

/-- The stable extension has exactly the constant projection as its residue. -/
theorem maximal_residue (v : Space (ZMod N)) (x : (ZMod N)ˣ) :
    Tendsto (fun s ↦ (s - 1) * matrixSeries (action (ZMod N)) s v x)
      (𝓝[≠] 1) (𝓝 (action (ZMod N) 0 v x)) := by
  simpa [principal, ZMod.card, div_self (NeZero.ne (N : ℂ))] using
    matrix_residue (action_extends _) v x

/-- With zero extension the same projection is weighted by the fraction of units. -/
theorem zero_residue (v : Space (ZMod N)) (x : (ZMod N)ˣ) :
    Tendsto (fun s ↦ (s - 1) * matrixSeries (zeroExtension N) s v x)
      (𝓝[≠] 1) (𝓝 (((N.totient : ℂ) / N) * action (ZMod N) 0 v x)) := by
  simpa only [zero_eigen, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient] using
    matrix_residue (zero_extends _) v x

/-- Each continued matrix entry is analytic off one. -/
theorem matrix_analytic (B : ZMod N →* End ℂ (Space (ZMod N)))
    (v : Space (ZMod N)) (x : (ZMod N)ˣ) {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ (fun z ↦ matrixSeries B z v x) s := by
  simp only [matrixSeries, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact univ.analyticAt_fun_sum fun j _ ↦
    (PeriodicSeries.analyticAt_extension (NeZero.pos N)
      (periodic (fun i ↦ if i = j then 1 else 0)) (.inr hs)).mul analyticAt_const

/-- The same joint basis diagonalizes the continued family off its possible pole. -/
theorem continued_wave (h : Extends B) {s : ℂ} (hs : s ≠ 1) (χ : DirichletCharacter ℂ N) :
    matrixSeries B s (wave χ) = series (h.eigen χ) s • wave χ := by
  funext x
  have hf : AnalyticOnNhd ℂ (fun z ↦ matrixSeries B z (wave χ) x) ({1}ᶜ : Set ℂ) :=
    fun _ hw ↦ matrix_analytic B _ _ hw
  have hg : AnalyticOnNhd ℂ (fun z ↦ series (h.eigen χ) z * wave χ x) ({1}ᶜ : Set ℂ) :=
    fun _ hw ↦ (PeriodicSeries.analyticAt_extension (NeZero.pos N)
      (periodic (h.eigen χ)) (.inr hw)).mul analyticAt_const
  have hc := (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg hc (z₀ := 2) (by simp) ?_ hs
  have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 2 :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [hV] with z hz
  exact congrFun (matrix_wave h hz χ) x

open scoped Classical in
/-- Determinant residue as a finite product, separating the principal line. -/
theorem determinant_residue (h : Extends B) :
    Tendsto (fun s ↦ (s - 1) * LinearMap.det (matrixSeries B s)) (𝓝[≠] 1)
      (𝓝 (((∑ j, h.eigen 1 j) / N) * ∏ χ ∈ univ.erase 1, series (h.eigen χ) 1)) := by
  have ht := tendsto_finsetProd (univ.erase (1 : DirichletCharacter ℂ N)) fun χ hχ ↦
    (analytic_eigen h (mem_erase.mp hχ).1 1).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℂ)))
  refine ((series_residue (h.eigen 1)).mul ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [det_wave _ _ (continued_wave h (show s ≠ 1 from hs)),
    ← mul_prod_erase _ _ (mem_univ (1 : DirichletCharacter ℂ N)), mul_assoc]

end TDCSG.Continuation.StrideMellin
