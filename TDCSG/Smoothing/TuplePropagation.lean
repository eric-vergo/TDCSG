/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.Separation
public import TDCSG.Smoothing.TupleArc

/-!
# Propagation of a product of circles

In a closed set invariant under simultaneous twists, the centers of whole
products of circles of prescribed positive radii can be rotated independently.
Each coordinate slice then fills the plane by the one-point propagation theorem.
-/

@[expose] public section

open Set Metric Filter

namespace TDCSG.Smoothing

variable {ι : Type*} {K : Set (ι → ℂ)} {f g : ℝ → ℝ} {x : ι → ℂ} {r : ι → ℝ}

/-- Centers whose entire product of circles of radii `r` lies in `K`. -/
def productSphereCenters (K : Set (ι → ℂ)) (r : ι → ℝ) : Set (ι → ℂ) :=
  {x | ∀ z : ι → ℂ, (∀ i, z i ∈ sphere (x i) (r i)) → z ∈ K}

theorem isClosed_productSphereCenters (hK : IsClosed K) (r : ι → ℝ) :
    IsClosed (productSphereCenters K r) := by
  have he : productSphereCenters K r =
      ⋂ v : {v : ι → ℂ // ∀ i, ‖v i‖ = r i}, (fun x ↦ x + v.val) ⁻¹' K := by
    ext x
    simp only [productSphereCenters, mem_ofPred_eq, mem_iInter, mem_preimage]
    constructor
    · intro hx v
      exact hx _ fun i ↦ by simpa [dist_eq_norm] using v.2 i
    · intro hx z hz
      have hv (i : ι) : ‖(z - x) i‖ = r i := by simpa [dist_eq_norm] using hz i
      simpa using hx ⟨z - x, hv⟩
  rw [he]
  exact isClosed_iInter fun v ↦ hK.preimage (continuous_id.add continuous_const)

variable [Finite ι]

/-- A common power of the twist suffices for each approximation, even when
the rotations of the centers are chosen independently. -/
theorem mapsTo_rotation_productSphereCenters {c : ℂ} (hK : IsClosed K)
    (hr : ∀ i, 0 < r i) (hcf : Continuous f) (hif : InjOn f (Ioi 0))
    (hF : MapsTo (fun z i ↦ twist c f (z i)) K K) (u : ι → Circle) :
    MapsTo (fun x i ↦ rotation c (u i) (x i))
      (productSphereCenters K r) (productSphereCenters K r) := by
  let := Fintype.ofFinite ι
  intro x hx z hz
  rw [← hK.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := (eventually_all.mpr fun i ↦
    eventually_iterate_twist_sphere (hr i) hε hcf hif (hz i)).exists
  choose w hw hdist using hn
  have hmem (m : ℕ) : (fun i ↦ (twist c f)^[m] (w i)) ∈ K := by
    induction m with
    | zero => exact hx w hw
    | succ m ih =>
      simpa only [Function.iterate_succ_apply'] using hF ih
  exact ⟨_, hmem n, by rw [dist_comm, dist_pi_lt_iff hε]; exact hdist⟩

private theorem eq_univ_of_independent_rotations {T : Set (ι → ℂ)}
    (hT : IsClosed T) (hx : x ∈ T)
    (h₀ : ∀ u : ι → Circle, MapsTo (fun z i ↦ rotation 0 (u i) (z i)) T T)
    (h₁ : ∀ u : ι → Circle, MapsTo (fun z i ↦ rotation 1 (u i) (z i)) T T) :
    T = univ := by
  classical
  let := Fintype.ofFinite ι
  have hslice (y : ι → ℂ) (hy : y ∈ T) (i : ι) (w : ℂ) :
      Function.update y i w ∈ T := by
    let S := (fun v : ℂ ↦ Function.update y i v) ⁻¹' T
    have hs : IsClosed S := hT.preimage (continuous_const.update i continuous_id)
    have himem : y i ∈ S := by simpa [S] using hy
    have hrot (c : ℂ)
        (hc : ∀ u : ι → Circle, MapsTo (fun z j ↦ rotation c (u j) (z j)) T T)
        (u : Circle) : MapsTo (rotation c u) S S := by
      intro v hv
      have hh := hc (Function.update (fun _ ↦ 1) i u)
        (show Function.update y i v ∈ T from hv)
      change Function.update y i (rotation c u v) ∈ T
      convert hh using 1
      funext j
      by_cases h : j = i <;> simp [h]
    have hfull (c : ℂ) (hc : ∀ u, MapsTo (rotation c u) S S) :
        sphere c ‖y i - c‖ ⊆ S := by
      intro v hv
      obtain ⟨u, rfl⟩ := exists_rotation_eq_of_norm_sub_eq (by simpa [dist_eq_norm] using hv)
      exact hc u himem
    have hf : Forward id id S := by
      constructor
      · exact fun v hv ↦ hrot 0 h₀ (Circle.exp (2 * Real.pi * ‖v - 0‖)) hv
      · exact fun v hv ↦ hrot 1 h₁ (Circle.exp (2 * Real.pi * ‖v - 1‖)) hv
    have he : S = univ := by
      by_cases h : y i = 0
      · exact eq_univ_of_sphere_subset Function.injective_id.injOn Function.injective_id.injOn
          hs hf (by simp [h]) (hfull 1 (hrot 1 h₁))
      · exact eq_univ_of_sphere_subset Function.injective_id.injOn Function.injective_id.injOn
          hs hf (norm_sub_pos_iff.mpr h) (hfull 0 (hrot 0 h₀))
    exact (show w ∈ S by rw [he]; exact mem_univ _)
  apply eq_univ_of_forall
  intro y
  have hpartial (s : Finset ι) : (fun i ↦ if i ∈ s then y i else x i) ∈ T := by
    induction s using Finset.induction_on with
    | empty => simpa using hx
    | @insert i s hi ih =>
      convert hslice _ ih i (y i) using 1
      funext j
      by_cases h : j = i <;> simp [h]
  simpa using hpartial Finset.univ

/-- A single product of nontrivial circles forces simultaneous density.
There is no small-turn hypothesis. -/
theorem eq_univ_of_product_sphere_subset (hcf : Continuous f) (hcg : Continuous g)
    (hif : InjOn f (Ioi 0)) (hig : InjOn g (Ioi 0)) (hK : IsClosed K)
    (h₀ : MapsTo (fun z i ↦ twist 0 f (z i)) K K)
    (h₁ : MapsTo (fun z i ↦ twist 1 g (z i)) K K)
    (hr : ∀ i, 0 < r i) (hx : x ∈ productSphereCenters K r) : K = univ := by
  have hcenters := eq_univ_of_independent_rotations (isClosed_productSphereCenters hK r) hx
    (mapsTo_rotation_productSphereCenters hK hr hcf hif h₀)
    (mapsTo_rotation_productSphereCenters hK hr hcg hig h₁)
  apply eq_univ_of_forall
  intro z
  have h : (fun i ↦ z i - (r i : ℂ)) ∈ productSphereCenters K r := by
    rw [hcenters]
    exact mem_univ _
  exact h z fun i ↦ by simp [abs_of_pos (hr i)]

/-- An orbit closure containing a Cartesian product of nontrivial circles
allows one common forward word to meet any finite list of open targets. -/
theorem denseRange_forwardWord_of_product_sphere (hcf : Continuous f) (hcg : Continuous g)
    (hif : InjOn f (Ioi 0)) (hig : InjOn g (Ioi 0)) {z : ι → ℂ}
    (hr : ∀ i, 0 < r i)
    (hx : x ∈ productSphereCenters (closure (range (fun l i ↦ forwardWord f g l (z i)))) r) :
    DenseRange (fun l i ↦ forwardWord f g l (z i)) := by
  apply dense_iff_closure_eq.mpr
  refine eq_univ_of_product_sphere_subset hcf hcg hif hig isClosed_closure ?_ ?_ hr hx
  · refine MapsTo.closure ?_ (continuous_pi fun i ↦ (continuous_twist hcf 0).comp
      (continuous_apply i))
    rintro _ ⟨l, rfl⟩
    exact ⟨l ++ [false], funext fun i ↦ forwardWord_append _ _ _ _ _⟩
  · refine MapsTo.closure ?_ (continuous_pi fun i ↦ (continuous_twist hcg 1).comp
      (continuous_apply i))
    rintro _ ⟨l, rfl⟩
    exact ⟨l ++ [true], funext fun i ↦ forwardWord_append _ _ _ _ _⟩

end TDCSG.Smoothing
