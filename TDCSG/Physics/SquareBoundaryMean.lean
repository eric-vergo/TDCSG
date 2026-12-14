/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareBoundaryRadial
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Abel means on the irrational square rotation
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift Finset
open scoped ComplexConjugate

namespace TDCSG.Physics.ActionReadout.Square.Census.Boundary

open Filter Topology AddCircle MeasureTheory
open scoped Real

abbrev Angle := AddCircle (2 * π)

local instance periodPos : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- Geometric averages sampled from an arbitrary starting point. -/
def average (x y : Angle) (f : C(Angle, ℂ)) (t : ℝ) : ℂ :=
  (1 - (t : ℂ)) * ∑' k : ℕ, f (x + k • y) * (t : ℂ) ^ k

def mean (f : C(Angle, ℂ)) := ∫ a, f a ∂haarAddCircle

theorem integrable_map (f : C(Angle, ℂ)) : Integrable f haarAddCircle :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable (x y : Angle) (f g : C(Angle, ℂ)) {t : ℝ}

theorem summable_average (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun k : ℕ ↦ f (x + k • y) * (t : ℂ) ^ k) := by
  apply ((summable_geometric_of_lt_one ht.1.le ht.2).mul_left ‖f‖).of_norm_bounded
  intro k
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (pow_nonneg ht.1.le _)

private theorem average_bound (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ‖average x y f t‖ ≤ ‖f‖ := by
  have hs := (summable_average x y f ht).hasSum
  have hu := (hasSum_geometric_of_lt_one ht.1.le ht.2).mul_left ‖f‖
  have h := hs.norm_le_of_bounded hu (by
    intro k
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (pow_nonneg ht.1.le _))
  rw [average, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le)]
  apply (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht.2.le)).trans_eq
  have := sub_pos.mpr ht.2
  field_simp

private theorem average_dist (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    dist (average x y f t) (average x y g t) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm]
  simpa only [average, ContinuousMap.sub_apply, sub_mul, (summable_average x y f ht).tsum_sub
    (summable_average x y g ht), mul_sub] using average_bound x y (f - g) ht

private theorem mean_dist : dist (mean f) (mean g) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm, mean, mean, ← integral_sub (integrable_map f) (integrable_map g)]
  simpa using norm_integral_le_of_norm_le_const (μ := (haarAddCircle : Measure Angle))
    (Filter.Eventually.of_forall (fun a ↦ (f - g).norm_coe_le_norm a))

private theorem average_character (hy : orderOf y.toCircle = 0) (n : ℤ) :
    Tendsto (average x y (_root_.fourier n)) (𝓝[<] 1) (𝓝 (mean (_root_.fourier n))) := by
  have hm : mean (_root_.fourier n) = ((Pi.single n 1 : ℤ → ℂ) 0) := by
    rw [← fourierCoeff_fourier (T := 2 * π)]
    simp [fourierCoeff, mean]
  rw [hm, Pi.single_apply]
  have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[<] 1) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))
  have hgeom (t : ℝ) (h : t ∈ Set.Ioo (0 : ℝ) 1) :
      average x y (_root_.fourier n) t =
          (1 - (t : ℂ)) * _root_.fourier n x / (1 - _root_.fourier n y * t) := by
    have hl : ‖_root_.fourier n y * (t : ℂ)‖ < 1 := by
      rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real,
        Real.norm_of_nonneg h.1.le]
      exact h.2
    have he (k : ℕ) : _root_.fourier n (x + k • y) * (t : ℂ) ^ k =
        _root_.fourier n x * (_root_.fourier n y * (t : ℂ)) ^ k := by
      rw [fourier_apply, smul_add, smul_comm n k, toCircle_add, toCircle_nsmul,
        Circle.coe_mul, Circle.coe_pow, mul_pow, mul_assoc, fourier_apply, fourier_apply]
    simp_rw [average, he, tsum_mul_left, tsum_geometric_of_norm_lt_one hl, div_eq_mul_inv,
      mul_assoc]
  split
  · rename_i h
    subst n
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    rw [hgeom _ ht, fourier_zero, fourier_zero, one_mul, mul_one, div_self]
    exact sub_ne_zero.mpr (by exact_mod_cast ht.2.ne')
  · rename_i hn
    have hne : 1 - _root_.fourier n y * (1 : ℂ) ≠ 0 := by
      rw [mul_one, sub_ne_zero, ne_comm, fourier_apply, toCircle_zsmul,
        Ne, Circle.coe_eq_one, zpow_eq_one_iff_modEq, hy]
      simpa [Int.ModEq] using Ne.symm hn
    have hlim := (((tendsto_const_nhds (x := (1 : ℂ))).sub ht).mul (tendsto_const_nhds
      (x := _root_.fourier n x))).div (tendsto_const_nhds.sub (tendsto_const_nhds.mul ht)) hne
    simp only [sub_self, zero_mul, zero_div] at hlim
    exact hlim.congr' (by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht using (hgeom t ht).symm)

private theorem average_polynomial (hy : orderOf y.toCircle = 0)
    (hf : f ∈ Submodule.span ℂ (Set.range _root_.fourier)) :
    Tendsto (average x y f) (𝓝[<] 1) (𝓝 (mean f)) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨n, rfl⟩ := h
    exact average_character x y hy n
  | zero => unfold average; simp [mean]
  | add f g _ _ ih jh =>
    have h : mean (f + g) = mean f + mean g :=
      integral_add (integrable_map f) (integrable_map g)
    rw [h]
    apply (ih.add jh).congr'
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    simp only [average, ContinuousMap.add_apply, add_mul, (summable_average x y f ht).tsum_add
      (summable_average x y g ht), mul_add]
  | smul c f _ ih =>
    have h : mean (c • f) = c * mean f := integral_const_mul _ _
    rw [h]
    apply (tendsto_const_nhds.mul ih).congr'
    exact Eventually.of_forall fun t ↦ by
      simp only [average, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]
      ring

/-- Irrational rotation averages converge for all continuous observables. -/
theorem average_tendsto (hy : orderOf y.toCircle = 0) :
    Tendsto (average x y f) (𝓝[<] 1) (𝓝 (mean f)) := by
  have hf : f ∈ (Submodule.span ℂ (Set.range _root_.fourier)).topologicalClosure := by
    rw [span_fourier_closure_eq_top]
    trivial
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / 3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (average_polynomial x y g hy hg) (ε / 3)
    (by positivity), Ioo_mem_nhdsLT zero_lt_one] with t htg ht
  apply (dist_triangle4 _ (average x y g t) (mean g) _).trans_lt
  linarith [average_dist x y f g ht, mean_dist g f, dist_comm f g]

end TDCSG.Physics.ActionReadout.Square.Census.Boundary
