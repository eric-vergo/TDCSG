/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Finite masks on summable functions

Each real line of frequencies has an analytic mask symbol, nonzero at the origin.
Once all character sums vanish, a finite product of two-term averages isolates
a given atom on any finite subset of the plane.
-/

open Complex Filter
open scoped Real Topology

namespace TDCSG.Walls.MaskSpectrum

noncomputable section

private def wave (p : ℂ →+ ℝ) (z : ℂ) : ℂ := exp (↑(p z) * I)

private theorem wave_norm (p : ℂ →+ ℝ) (z : ℂ) : ‖wave p z‖ = 1 :=
  norm_exp_ofReal_mul_I _

private theorem wave_add (p : ℂ →+ ℝ) (z a : ℂ) :
    wave p (z + a) = wave p z * wave p a := by
  rw [wave, map_add, ofReal_add, add_mul, exp_add]
  rfl

private theorem wave_sum (p q : ℂ →+ ℝ) (z : ℂ) :
    wave (p + q) z = wave p z * wave q z := by
  rw [wave, AddMonoidHom.add_apply, ofReal_add, add_mul, exp_add]
  rfl

variable {c : ℂ → ℂ} {A : Finset ℂ}

private theorem summable_wave (hc : Summable c) (p : ℂ →+ ℝ) (x : ℂ) :
    Summable (fun z ↦ c z * wave p (z - x)) :=
  .of_norm_bounded hc.norm fun z ↦ by simp [wave_norm]

private theorem symbol_mul (hc : Summable c)
    (hz : ∀ z, ∑ a ∈ A, c (z - a) = 0) (x : ℂ) (p : ℂ →+ ℝ) :
    (∑ a ∈ A, wave p a) * ∑' z, c z * wave p (z - x) = 0 := by
  let f (a z : ℂ) := c (z - a) * wave p (z - x)
  have hf (a : ℂ) (_ : a ∈ A) : Summable (f a) :=
    summable_wave ((Equiv.subRight a).summable_iff.mpr hc) p x
  calc
    _ = ∑ a ∈ A, ∑' z, f a z := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← (Equiv.addRight a).tsum_eq (f a), ← tsum_mul_left]
      refine tsum_congr fun z ↦ ?_
      change _ = c (z + a - a) * wave p (z + a - x)
      rw [add_sub_cancel_right, add_sub_right_comm, wave_add]
      ac_rfl
    _ = ∑' z, ∑ a ∈ A, f a z := (Summable.tsum_finsetSum hf).symm
    _ = 0 := by simp only [f, ← Finset.sum_mul, hz, zero_mul, tsum_zero]

private theorem transform_eq_zero (ha : A.Nonempty) (hc : Summable c)
    (hz : ∀ z, ∑ a ∈ A, c (z - a) = 0) (x : ℂ) (p : ℂ →+ ℝ) :
    ∑' z, c z * wave p (z - x) = 0 := by
  let m (t : ℝ) := ∑ a ∈ A, wave (t • p) a
  let f (t : ℝ) := ∑' z, c z * wave (t • p) (z - x)
  have hm : AnalyticOnNhd ℝ m Set.univ := by
    intro t _
    refine Finset.analyticAt_fun_sum _ fun a _ ↦ ?_
    simp only [wave, AddMonoidHom.smul_apply, smul_eq_mul, ofReal_mul]
    exact analyticAt_cexp.restrictScalars.comp
      (((ofRealCLM.analyticAt t).mul analyticAt_const).mul analyticAt_const)
  have hf : Continuous f := by
    refine continuous_tsum (fun z ↦ ?_) hc.norm fun z t ↦ ?_
    · simp only [wave, AddMonoidHom.smul_apply, smul_eq_mul]
      fun_prop
    · simp only [norm_mul, wave_norm, mul_one, le_refl]
  by_contra h
  have hn : f 1 ≠ 0 := by simpa only [f, one_smul] using h
  have he : m = fun _ ↦ 0 := by
    refine hm.eq_of_eventuallyEq (z₀ := 1) analyticOnNhd_const ?_
    filter_upwards [hf.continuousAt.eventually_ne hn] with t ht
    exact (mul_eq_zero.mp (symbol_mul hc hz x (t • p))).resolve_right ht
  have h₀ := congrFun he 0
  simp [m, wave, ha.card_pos.ne'] at h₀

private theorem exists_wave {x y : ℂ} (hy : y ≠ x) : ∃ q : ℂ →+ ℝ, wave q (y - x) = -1 := by
  let q : ℂ →+ ℝ := {
    toFun := fun z ↦ (z / (y - x)).re * π
    map_zero' := by simp
    map_add' := fun a b ↦ by rw [add_div, add_re, add_mul] }
  refine ⟨q, ?_⟩
  change exp (↑(((y - x) / (y - x)).re * π) * I) = -1
  rw [div_self (sub_ne_zero.mpr hy), one_re, one_mul, exp_pi_mul_I]

private theorem isolate (hc : Summable c) (x : ℂ)
    (hf : ∀ p : ℂ →+ ℝ, ∑' z, c z * wave p (z - x) = 0) (S : Finset ℂ) :
    ∃ d : ℂ → ℂ, (∀ z, ‖d z‖ ≤ ‖c z‖) ∧ d x = c x ∧ (∀ z ∈ S, z ≠ x → d z = 0) ∧
      ∀ p : ℂ →+ ℝ, ∑' z, d z * wave p (z - x) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨c, fun _ ↦ le_rfl, rfl, by simp, hf⟩
  | @insert y S _ ih =>
    obtain ⟨d, hle, hdx, hz, hd⟩ := ih
    by_cases hy : y = x
    · exact ⟨d, hle, hdx, fun z h hne ↦ hz z ((Finset.mem_insert.mp h).resolve_left
        (hy ▸ hne)) hne, hd⟩
    obtain ⟨q, hq⟩ := exists_wave hy
    refine ⟨fun z ↦ (d z + d z * wave q (z - x)) / 2, ?_, ?_, ?_, ?_⟩
    · intro z
      rw [norm_div, norm_ofNat, div_le_iff₀ (by norm_num)]
      apply (norm_add_le ..).trans
      rw [norm_mul, wave_norm, mul_one, ← mul_two]
      exact mul_le_mul_of_nonneg_right (hle z) (by norm_num)
    · simp [wave, hdx, add_self_div_two]
    · intro z h hne
      rcases Finset.mem_insert.mp h with rfl | hm
      · simp [hq]
      · simp [hz z hm hne]
    · intro p
      have hs := Summable.of_norm_bounded hc.norm hle
      calc
        _ = ∑' z, (d z * wave p (z - x) + d z * wave (q + p) (z - x)) / 2 := by
          refine tsum_congr fun z ↦ ?_
          rw [wave_sum, div_mul_eq_mul_div, add_mul, mul_assoc]
        _ = 0 := by
          rw [tsum_div_const, (summable_wave hs p x).tsum_add (summable_wave hs (q + p) x),
            hd, hd, add_zero, zero_div]

/-- A finite nonempty mask acts injectively by convolution on absolutely summable
functions on the plane, with counting measure and arbitrary support. -/
public theorem cancel (A : Finset ℂ) (ha : A.Nonempty) (c : ℂ → ℂ) (hc : Summable c)
    (hz : ∀ z, ∑ a ∈ A, c (z - a) = 0) (x : ℂ) : c x = 0 := by
  classical
  choose d hle hdx hzero hd using isolate hc x (transform_eq_zero ha hc hz x)
  let g (z : ℂ) := if z = x then c x else 0
  have lim : Tendsto (fun S ↦ ∑' z, d S z) atTop (𝓝 (∑' z, g z)) := by
    refine tendsto_tsum_of_dominated_convergence hc.norm (fun z ↦ ?_) (.of_forall hle)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ({z} : Finset ℂ)] with S hS
    by_cases he : z = x
    · simp [he, g, hdx]
    · simp [g, he, hzero S z (hS (Finset.mem_singleton_self _)) he]
  have hsum (S : Finset ℂ) : ∑' z, d S z = 0 := by simpa [wave] using hd S 0
  simpa [hsum, g] using tendsto_nhds_unique lim
    (tendsto_const_nhds.congr (fun S ↦ (hsum S).symm))

end

end TDCSG.Walls.MaskSpectrum
