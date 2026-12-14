/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.Circle

import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Perfect

/-!
# Propagation from one circle

In a closed forward-invariant set, a full circle has a dense subset of points
whose turns about any distinct center are irrational. The centers of contained
circles of a fixed positive radius are therefore invariant under all rotations
about `0` and `1`.
-/

@[expose] public section

open Set Metric

namespace TDCSG.Smoothing

noncomputable section

private theorem dense_compl_countable_circle {T : Set Circle} (hT : T.Countable) :
    Dense Tᶜ := by
  let : Nontrivial Circle := ⟨⟨1, -1, fun h ↦ by
    have h' := congrArg (fun u : Circle ↦ (u : ℂ)) h
    norm_num at h'⟩⟩
  have hd : Dense (⋂ u ∈ T, ({u} : Set Circle)ᶜ) :=
    dense_biInter_of_isOpen (fun _ _ ↦ isOpen_compl_singleton) hT
      (fun u _ ↦ interior_eq_empty_iff_dense_compl.mp (interior_singleton u))
  convert hd using 1
  ext u
  simp only [mem_compl_iff, mem_iInter, mem_singleton_iff]
  exact ⟨fun h v hv e ↦ h (e ▸ hv), fun h hu ↦ h u hu rfl⟩

private theorem countable_rational_turns {c x : ℂ} {R : ℝ} {f : ℝ → ℝ}
    (hxc : x ≠ c) (hf : InjOn f (Ioi 0)) :
    {z ∈ sphere x R | ¬ Irrational (f ‖z - c‖)}.Countable := by
  let A (q : ℚ) := {z ∈ sphere x R | 0 < ‖z - c‖ ∧ f ‖z - c‖ = q}
  have hfin (q : ℚ) : (A q).Finite := by
    by_cases h : (A q).Nonempty
    · obtain ⟨p, hp⟩ := h
      refine (sphere_inter_sphere_finite hxc R ‖p - c‖).subset fun z hz ↦ ⟨hz.1, ?_⟩
      rw [mem_sphere, dist_eq_norm]
      exact hf hz.2.1 hp.2.1 (hz.2.2.trans hp.2.2.symm)
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact finite_empty
  refine Countable.mono ?_ ((finite_singleton c).countable.union
    (countable_iUnion fun q ↦ (hfin q).countable))
  intro z hz
  by_cases hzc : z = c
  · exact Or.inl (mem_singleton_iff.mpr hzc)
  obtain ⟨q, hq⟩ := not_not.mp hz.2
  exact Or.inr (mem_iUnion.mpr ⟨q, hz.1, norm_pos_iff.mpr (sub_ne_zero.mpr hzc), hq.symm⟩)

private theorem rotation_mem_of_mem_sphere {c x : ℂ} {R : ℝ} {f : ℝ → ℝ} {K : Set ℂ}
    (hxc : x ≠ c) (hR : 0 < R) (hf : InjOn f (Ioi 0)) (hK : IsClosed K)
    (hF : MapsTo (twist c f) K K) (hx : sphere x R ⊆ K) (u : Circle) :
    MapsTo (rotation c u) (sphere x R) K := by
  let φ (v : Circle) := rotation x v (x + R)
  have hφsphere (v : Circle) : φ v ∈ sphere x R := by
    rw [mem_sphere, dist_eq_norm, norm_rotation_sub]
    simp [abs_of_pos hR]
  have hφcont : Continuous φ := continuous_rotation_left x (x + R)
  have hφinj : Function.Injective φ := by
    intro a b hab
    have h' : (a : ℂ) * (R : ℂ) = (b : ℂ) * (R : ℂ) := by
      simpa [φ, rotation] using hab
    exact Subtype.ext ((mul_left_inj' (by exact_mod_cast hR.ne' : (R : ℂ) ≠ 0)).mp h')
  have hd : Dense (φ ⁻¹' {z ∈ sphere x R | ¬ Irrational (f ‖z - c‖)})ᶜ :=
    dense_compl_countable_circle ((countable_rational_turns hxc hf).preimage hφinj)
  have hclosed : IsClosed ((rotation c u ∘ φ) ⁻¹' K) :=
    hK.preimage ((continuous_rotation c u).comp hφcont)
  have hsub : (φ ⁻¹' {z ∈ sphere x R | ¬ Irrational (f ‖z - c‖)})ᶜ ⊆
      (rotation c u ∘ φ) ⁻¹' K := by
    intro v hv
    have hi : Irrational (f ‖φ v - c‖) :=
      not_not.mp fun h ↦ hv ⟨hφsphere v, h⟩
    exact sphere_subset_of_irrational_turn hK hF (hx (hφsphere v)) hi (by
      rw [Function.comp_apply, mem_sphere, dist_eq_norm, norm_rotation_sub])
  intro z hz
  have heq : ‖z - x‖ = ‖x + (R : ℂ) - x‖ := by
    simpa [dist_eq_norm, abs_of_pos hR] using hz
  obtain ⟨v, rfl⟩ := exists_rotation_eq_of_norm_sub_eq heq
  exact closure_minimal hsub hclosed (hd v)

/-- Centers of circles of radius `R` contained in `K`. -/
def sphereCenters (K : Set ℂ) (R : ℝ) : Set ℂ := {x | sphere x R ⊆ K}

theorem isClosed_sphereCenters {K : Set ℂ} (hK : IsClosed K) (R : ℝ) :
    IsClosed (sphereCenters K R) := by
  have heq : sphereCenters K R = ⋂ v : {v : ℂ // ‖v‖ = R}, (fun x ↦ x + (v : ℂ)) ⁻¹' K := by
    ext x
    simp only [sphereCenters, mem_ofPred_eq, mem_iInter, mem_preimage]
    constructor
    · intro hx v
      apply hx
      simpa [mem_sphere, dist_eq_norm] using v.2
    · intro hx z hz
      have hzx : ‖z - x‖ = R := by simpa [dist_eq_norm] using hz
      simpa [add_comm x] using hx ⟨z - x, hzx⟩
  rw [heq]
  exact isClosed_iInter fun v ↦ hK.preimage (continuous_id.add continuous_const)

private theorem dist_rotation_rotation (c : ℂ) (u : Circle) (x y : ℂ) :
    dist (rotation c u x) (rotation c u y) = dist x y := by
  have h : rotation c u x - rotation c u y = (u : ℂ) * (x - y) := by
    unfold rotation
    ring
  simp [dist_eq_norm, h]

/-- Full circles in a closed forward-invariant set can be rotated about the twist center. -/
theorem mapsTo_rotation_sphereCenters {K : Set ℂ} {c : ℂ} {f : ℝ → ℝ} {R : ℝ}
    (hK : IsClosed K) (hR : 0 < R) (hf : InjOn f (Ioi 0))
    (hF : MapsTo (twist c f) K K) (u : Circle) :
    MapsTo (rotation c u) (sphereCenters K R) (sphereCenters K R) := by
  intro x hx
  by_cases hxc : x = c
  · subst x
    simpa [rotation] using hx
  intro z hz
  have hu : ∀ w : ℂ, rotation c u (rotation c u⁻¹ w) = w := fun w ↦ by
    rw [← rotation_mul, mul_inv_cancel, rotation_one]
  have hm : rotation c u⁻¹ z ∈ sphere x R := by
    rw [mem_sphere, ← dist_rotation_rotation c u, hu, ← mem_sphere]
    exact hz
  simpa only [hu] using rotation_mem_of_mem_sphere hxc hR hf hK hF hx u hm

private theorem sub_eq_norm_ratio_mul_of_closest {x y c : ℂ} (hy : y ≠ c)
    (hmin : ∀ u : Circle, dist x y ≤ dist (rotation c u x) y) :
    x - c = (↑(‖x - c‖ / ‖y - c‖) : ℂ) * (y - c) := by
  let ρ := ‖x - c‖ / ‖y - c‖
  let v := x - c
  let w := y - c
  let a := (ρ : ℂ) * w
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)
  have ha : ‖a‖ = ‖v‖ := by
    simp [a, ρ, v, w, hw]
  have hcanon : ‖c + a - c‖ = ‖x - c‖ := by simpa using ha
  obtain ⟨u, hu⟩ := exists_rotation_eq_of_norm_sub_eq hcanon
  have hle : ‖v - w‖ ≤ ‖a - w‖ := by
    have hvw : v - w = x - y := by dsimp [v, w]; ring
    have haw : a - w = c + a - y := by dsimp [w]; ring
    simpa [hu, dist_eq_norm, hvw, haw] using hmin u
  have hsq : Complex.normSq (v - w) ≤ Complex.normSq (a - w) := by
    simpa only [Complex.normSq_eq_norm_sq, sq] using
      mul_le_mul hle hle (norm_nonneg _) (norm_nonneg _)
  have hnorm : Complex.normSq a = Complex.normSq v := by
    simp only [Complex.normSq_eq_norm_sq, ha]
  simp only [Complex.normSq_sub, hnorm] at hsq
  have hRe (z : ℂ) : (z * (starRingEnd ℂ) a).re = ρ * (z * (starRingEnd ℂ) w).re := by
    change (z * (starRingEnd ℂ) ((ρ : ℂ) * w)).re = _
    rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.re_ofReal_mul]
  have hnormRe : ρ * (a * (starRingEnd ℂ) w).re = Complex.normSq a := by
    rw [← hRe a, Complex.mul_conj, Complex.ofReal_re]
  have hbound : Complex.normSq a ≤ (v * (starRingEnd ℂ) a).re := by
    rw [hRe, ← hnormRe]
    exact mul_le_mul_of_nonneg_left (by linarith) hρ
  have hzero : Complex.normSq (v - a) ≤ 0 := by
    rw [Complex.normSq_sub, ← hnorm]
    linarith
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp (le_antisymm hzero (Complex.normSq_nonneg _)))

private theorem eq_univ_of_rotations {T : Set ℂ} (hT : IsClosed T) (hne : T.Nonempty)
    (h₀ : ∀ u : Circle, MapsTo (rotation 0 u) T T)
    (h₁ : ∀ u : Circle, MapsTo (rotation 1 u) T T) : T = univ := by
  have hnreal : {y : ℂ | y.im ≠ 0} ⊆ T := by
    intro y hy
    obtain ⟨x, hx, hdist⟩ := hT.exists_infDist_eq_dist hne y
    have hmin {c : ℂ} (h : ∀ u : Circle, MapsTo (rotation c u) T T) (u : Circle) :
        dist x y ≤ dist (rotation c u x) y := by
      rw [dist_comm x y, ← hdist, dist_comm]
      exact infDist_le_dist_of_mem (h u hx)
    have hy₀ : y ≠ 0 := fun h ↦ hy (by simp [h])
    have hy₁ : y ≠ 1 := fun h ↦ hy (by simp [h])
    have hEq₀ := sub_eq_norm_ratio_mul_of_closest hy₀ (hmin h₀)
    have hEq₁ := sub_eq_norm_ratio_mul_of_closest hy₁ (hmin h₁)
    have him₀ := congrArg Complex.im hEq₀
    have him₁ := congrArg Complex.im hEq₁
    simp only [Complex.sub_im, Complex.one_im, sub_zero,
      Complex.im_ofReal_mul] at him₀ him₁
    have hratio : ‖x‖ / ‖y‖ = ‖x - 1‖ / ‖y - 1‖ :=
      (mul_left_inj' hy).mp (him₀.symm.trans him₁)
    rw [← hratio] at hEq₁
    simp only [sub_zero] at hEq₀ hEq₁
    have hreal₀ := congrArg Complex.re hEq₀
    have hreal₁ := congrArg Complex.re hEq₁
    simp only [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul] at hreal₀ hreal₁
    have hratio' : ‖x‖ / ‖y‖ = 1 := by nlinarith
    rw [hratio', Complex.ofReal_one, one_mul] at hEq₀
    simpa [← hEq₀] using hx
  have hd : Dense {y : ℂ | y.im ≠ 0} := by
    intro y
    by_cases hy : y.im = 0
    · refine Metric.mem_closure_iff.mpr fun ε hε ↦ ⟨y + (↑(ε / 2) : ℂ) * Complex.I, ?_, ?_⟩
      · simp only [mem_ofPred_eq, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, hy,
          zero_add, mul_one]
        positivity
      · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        linarith
    · exact subset_closure hy
  exact eq_univ_of_forall fun y ↦ closure_minimal hnreal hT (hd y)

/-- A closed forward-invariant set containing a positive-radius circle fills the plane. -/
theorem eq_univ_of_sphere_subset {f g : ℝ → ℝ} {K : Set ℂ} {x : ℂ} {R : ℝ}
    (hf : InjOn f (Ioi 0)) (hg : InjOn g (Ioi 0)) (hK : IsClosed K) (hF : Forward f g K)
    (hR : 0 < R) (hx : sphere x R ⊆ K) : K = univ := by
  have hcenters := eq_univ_of_rotations (isClosed_sphereCenters hK R) ⟨x, hx⟩
    (mapsTo_rotation_sphereCenters hK hR hf hF.1) (mapsTo_rotation_sphereCenters hK hR hg hF.2)
  refine eq_univ_of_forall fun z ↦ ?_
  have hz : z - (R : ℂ) ∈ sphereCenters K R := hcenters ▸ mem_univ _
  apply hz
  rw [mem_sphere, dist_eq_norm]
  have : z - (z - (R : ℂ)) = (R : ℂ) := by ring
  simp [this, abs_of_pos hR]

end

end TDCSG.Smoothing
