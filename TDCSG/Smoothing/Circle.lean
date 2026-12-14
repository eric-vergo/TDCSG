/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.Basic
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Circles for radial rotations

Irrational turns fill their circles in any closed forward-invariant set.
We also record finiteness of the intersection of circles with distinct centers.
-/

@[expose] public section

open Set Metric
open scoped Real

namespace TDCSG.Smoothing

noncomputable section

theorem continuous_phase : Continuous phase :=
  continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))

theorem exists_phase_eq (u : Circle) : ∃ t : ℝ, phase t = (u : ℂ) := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  refine ⟨θ / (2 * π), ?_⟩
  rw [phase, mul_comm (2 * π), div_mul_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0)]

/-- Rotation about `c` by the unit complex number `u`. -/
def rotation (c : ℂ) (u : Circle) (z : ℂ) : ℂ := c + (u : ℂ) * (z - c)

@[simp] theorem rotation_one (c z : ℂ) : rotation c 1 z = z := by simp [rotation]

@[simp] theorem rotation_mul (c : ℂ) (u v : Circle) (z : ℂ) :
    rotation c (u * v) z = rotation c u (rotation c v z) := by
  simp [rotation, mul_assoc]

theorem continuous_rotation (c : ℂ) (u : Circle) : Continuous (rotation c u) :=
  continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))

theorem continuous_rotation_left (c z : ℂ) : Continuous (fun u ↦ rotation c u z) :=
  continuous_const.add (continuous_subtype_val.mul continuous_const)

@[simp] theorem norm_rotation_sub (c : ℂ) (u : Circle) (z : ℂ) :
    ‖rotation c u z - c‖ = ‖z - c‖ := by simp [rotation]

theorem exists_rotation_eq_of_norm_sub_eq {c z w : ℂ} (h : ‖w - c‖ = ‖z - c‖) :
    ∃ u : Circle, rotation c u z = w := by
  by_cases hz : z = c
  · have hw : w = c := by simpa [hz, sub_eq_zero] using h
    exact ⟨1, by simp [hw, hz]⟩
  have hn : z - c ≠ 0 := sub_ne_zero.mpr hz
  have hu : ‖(w - c) / (z - c)‖ = 1 := by
    rw [norm_div, h, div_self (norm_ne_zero_iff.mpr hn)]
  refine ⟨⟨_, mem_sphere_zero_iff_norm.mpr hu⟩, ?_⟩
  change c + ((w - c) / (z - c)) * (z - c) = w
  rw [div_mul_cancel₀ _ hn, add_comm, sub_add_cancel]

/-- Distances to `0` and `1` determine a point up to complex conjugation. -/
theorem eq_or_eq_conj_of_norm_eq_of_norm_sub_one_eq {z w : ℂ}
    (h₀ : ‖z‖ = ‖w‖) (h₁ : ‖z - 1‖ = ‖w - 1‖) :
    z = w ∨ z = (starRingEnd ℂ) w := by
  have hs₀ : Complex.normSq z = Complex.normSq w := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h₀]
  have hs₁ : Complex.normSq (z - 1) = Complex.normSq (w - 1) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h₁]
  simp only [Complex.normSq_sub, hs₀, map_one, mul_one] at hs₁
  have hr : z.re = w.re := by linarith
  rw [Complex.normSq_apply, Complex.normSq_apply, hr] at hs₀
  have hi : z.im ^ 2 = w.im ^ 2 := by nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with hi | hi
  · exact Or.inl (Complex.ext hr hi)
  · exact Or.inr (Complex.ext (by simpa using hr) (by simpa using hi))

/-- Circles about different centers have finite intersection. -/
theorem sphere_inter_sphere_finite {x c : ℂ} (hxc : x ≠ c) (R r : ℝ) :
    (sphere x R ∩ sphere c r).Finite := by
  by_cases h : (sphere x R ∩ sphere c r).Nonempty
  · obtain ⟨p, hp⟩ := h
    have hne : c - x ≠ 0 := sub_ne_zero.mpr hxc.symm
    let φ (z : ℂ) := (z - x) / (c - x)
    have hφ : Function.Injective φ := fun a b hab ↦ by
      have : a - x = b - x := (div_left_inj₀ hne).mp hab
      exact sub_left_inj.mp this
    have hsubset : sphere x R ∩ sphere c r ⊆ φ ⁻¹' {φ p, (starRingEnd ℂ) (φ p)} := by
      intro z hz
      have h₀ : ‖φ z‖ = ‖φ p‖ := by
        simp only [φ, norm_div, ← dist_eq_norm, Metric.mem_sphere.mp hz.1,
          Metric.mem_sphere.mp hp.1]
      have hφ₁ (w : ℂ) : φ w - 1 = (w - c) / (c - x) := by
        dsimp [φ]
        field_simp
        ring
      have h₁ : ‖φ z - 1‖ = ‖φ p - 1‖ := by
        simp only [hφ₁, norm_div, ← dist_eq_norm, Metric.mem_sphere.mp hz.2,
          Metric.mem_sphere.mp hp.2]
      simpa using eq_or_eq_conj_of_norm_eq_of_norm_sub_one_eq h₀ h₁
    exact ((Set.Finite.insert _ (Set.finite_singleton _)).preimage hφ.injOn).subset hsubset
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact finite_empty

private theorem closure_nsmul_turn_subset {c z : ℂ} {f : ℝ → ℝ} {K : Set ℂ}
    (hK : IsClosed K) (hF : MapsTo (twist c f) K K) (hz : z ∈ K) :
    closure (range (fun n : ℕ ↦ n • (f ‖z - c‖ : AddCircle (1 : ℝ)))) ⊆
      (fun v : AddCircle (1 : ℝ) ↦ rotation c (AddCircle.toCircle v) z) ⁻¹' K := by
  refine closure_minimal ?_ (hK.preimage ((continuous_rotation_left c z).comp
    AddCircle.continuous_toCircle))
  rintro _ ⟨n, rfl⟩
  change c + (AddCircle.toCircle (n • (f ‖z - c‖ : AddCircle (1 : ℝ))) : ℂ) *
    (z - c) ∈ K
  rw [← AddCircle.coe_nsmul, AddCircle.toCircle_apply_mk, div_one, nsmul_eq_mul, ← phase,
    ← iterate_twist]
  exact hF.iterate n hz

/-- Recurrence puts integer multiples of a turn in any closed forward-invariant set. -/
theorem int_turn_mem {c z : ℂ} {f : ℝ → ℝ} {K : Set ℂ}
    (hK : IsClosed K) (hF : MapsTo (twist c f) K K) (hz : z ∈ K) (n : ℤ) :
    c + phase (n * f ‖z - c‖) * (z - c) ∈ K := by
  have hsub := closure_nsmul_turn_subset hK hF hz
  rw [← closure_range_zsmul_eq_nsmul] at hsub
  have hn := hsub (subset_closure (mem_range_self n))
  change c + (AddCircle.toCircle (n • (f ‖z - c‖ : AddCircle (1 : ℝ))) : ℂ) *
    (z - c) ∈ K at hn
  rwa [← AddCircle.coe_zsmul, AddCircle.toCircle_apply_mk, div_one, zsmul_eq_mul, ← phase] at hn

/-- An irrational forward turn supplies every point of its circle in a closed set. -/
theorem sphere_subset_of_irrational_turn {c z : ℂ} {f : ℝ → ℝ} {K : Set ℂ}
    (hK : IsClosed K) (hF : MapsTo (twist c f) K K) (hz : z ∈ K)
    (hi : Irrational (f ‖z - c‖)) : sphere c ‖z - c‖ ⊆ K := by
  have hd : DenseRange (fun n : ℕ ↦ n • (f ‖z - c‖ : AddCircle (1 : ℝ))) :=
    denseRange_zsmul_iff_nsmul.mp <| AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hi)
  intro w hw
  obtain ⟨u, rfl⟩ := exists_rotation_eq_of_norm_sub_eq (by simpa [dist_eq_norm] using hw)
  obtain ⟨v, hv⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective u
  rw [AddCircle.homeomorphCircle_apply] at hv
  rw [← hv]
  exact closure_nsmul_turn_subset hK hF hz (hd v)

end

end TDCSG.Smoothing
