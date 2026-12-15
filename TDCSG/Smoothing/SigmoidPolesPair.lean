/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.SigmoidPolesRight

import Mathlib.Topology.Perfect
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Freeing a centered antipodal pair

At the vertical position opposite right rotations preserve conjugacy.
The shared left radius varies along that family, so a common left rotation
of the two points alone is possible. Away from the original radius this
breaks the obstruction to an individual right rotation.
-/

public section

open Complex Filter Metric Set
open scoped ComplexConjugate Real Topology

namespace TDCSG.Smoothing.SigmoidPoles

variable {ι : Type*} {K : Set (ι → ℂ)} {s R h r : ℝ} {n : ℕ} {z : ι → ℂ} {f : ℝ → ℝ}
local notation "G" => logisticTurns (· ^ 2) s n R h

private theorem arc_ne_zero {p : ℂ} (hp : 1 < ‖p - 1‖) (u : Circle) :
    0 < ‖rotation 1 u p‖ := by
  apply norm_pos_iff.mpr
  intro he
  have h := norm_rotation_sub 1 u p
  rw [he, zero_sub, norm_neg, norm_one] at h
  exact hp.ne h

private theorem arc_varies (hif : InjOn f (Ioi 0)) {p : ℂ} (hp : 1 < ‖p - 1‖)
    (u : Circle) : ¬∀ᶠ v in 𝓝 u, f ‖rotation 1 v p‖ = f ‖rotation 1 u p‖ := by
  let : Nontrivial Circle := ⟨⟨1, -1, fun h ↦ by
    have h' := congrArg (fun u : Circle ↦ (u : ℂ)) h
    norm_num at h'⟩⟩
  have hinj : Function.Injective (fun v ↦ rotation 1 v p) := by
    intro v w he
    have hn : p - 1 ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hp)
    exact Subtype.ext (mul_right_cancel₀ hn (add_left_cancel he))
  intro ha
  apply (infinite_of_mem_nhds u ha)
  refine (sphere_inter_sphere_finite one_ne_zero ‖p - 1‖ ‖rotation 1 u p‖).of_injOn ?_ hinj.injOn
  intro v hv
  exact ⟨by simp, by
    simpa [dist_eq_norm] using hif (arc_ne_zero hp v) (arc_ne_zero hp u) hv⟩

variable [Finite ι] [DecidableEq ι]

private theorem left_of_right (hK : IsClosed K)
    (hL : MapsTo (fun y i ↦ twist 0 f (y i)) K K)
    (hcf : Continuous f) (hif : InjOn f (Ioi 0)) {i : ι} (hp : 1 < ‖z i - 1‖)
    (hA : ∀ u, Function.update z i (rotation 1 u (z i)) ∈ K) (v : Circle) :
    Function.update z i ((v : ℂ) * z i) ∈ K := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective v
  let y (u : Circle) := Function.update z i (rotation 1 u (z i))
  have hc : Continuous y := continuous_const.update i (continuous_rotation_left 1 (z i))
  have he := swing_of_varying_radius hK hL hcf hc hA {i} (fun u ↦ ‖rotation 1 u (z i)‖)
    (by intro x j hj; rw [Finset.mem_singleton.mp hj]; simp [y])
    (by intro x w j hj; simp [y, Finset.mem_singleton.mpr.mt hj]) (arc_varies hif hp) 1 t
  have hy : y 1 = z := by simp [y]
  rw [hy] at he
  convert he using 1
  funext j
  by_cases hj : j = i <;> simp [swing, hj, Circle.coe_exp]

/-- Opposite right rotations of a vertical centered pair give a full right
rotation of its first point with all other coordinates fixed. -/
theorem free_pair (hs : s ≠ 0) (hn : n ≠ 0) (hh : h ≠ 0)
    (hK : IsClosed K) (hL : MapsTo (fun y i ↦ twist 0 f (y i)) K K)
    (hT : MapsTo (fun y i ↦ twist 1 G (y i)) K K)
    (hcf : Continuous f) (hif : InjOn f (Ioi 0))
    {i j : ι} (hij : i ≠ j) (hd : z j ≠ z i) (hconj : z j = conj (z i))
    (hp : 1 < ‖z i - 1‖) (hR : ‖z i‖ ^ 2 + 1 = R ^ 2)
    (hA : ∀ u : Circle, Function.update (Function.update z i (rotation 1 u (z i))) j
      (rotation 1 u⁻¹ (z j)) ∈ K) (v : Circle) :
    Function.update z i (rotation 1 v (z i)) ∈ K := by
  let p (u : Circle) := rotation 1 u (z i)
  let y (u : Circle) := Function.update (Function.update z i (p u)) j (conj (p u))
  have hi (u : Circle) : y u i = p u := by simp [y, hij]
  have hj (u : Circle) : y u j = conj (p u) := by simp [y]
  have hy : y 1 = z := by
    funext k
    by_cases hkj : k = j
    · simp [hkj, hj, p, hconj]
    by_cases hki : k = i <;> simp [y, hkj, hki, hij, p]
  have hc : Continuous p := continuous_rotation_left 1 (z i)
  have hcy : Continuous y :=
    (continuous_const.update i hc).update j (continuous_conj.comp hc)
  have hmem (u : Circle) : y u ∈ K := by
    have he : rotation 1 u⁻¹ (z j) = conj (p u) := by
      simp only [p, rotation, hconj, Circle.coe_inv_eq_conj, map_add, map_one, map_mul, map_sub]
    have hm := hA u
    rw [he] at hm
    exact hm
  have hr (u : Circle) (l) (hl : l ∈ ({i, j} : Finset ι)) : ‖y u l‖ = ‖p u‖ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> simp [hi, hj]
  have hswing := swing_of_varying_radius hK hL hcf hcy hmem {i, j} (fun u ↦ ‖p u‖) hr
    (by intro u w l hl; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        simp [y, hl.1, hl.2]) (arc_varies hif hp)
  have hm : ∀ᶠ u in 𝓝 (1 : Circle), y u j ≠ y u i :=
    (isOpen_ne_fun ((continuous_apply j).comp hcy) ((continuous_apply i).comp hcy)).mem_nhds
      (show y 1 j ≠ y 1 i by rw [hy]; exact hd)
  have hfre : ∃ᶠ u in 𝓝 (1 : Circle), f ‖p u‖ ≠ f ‖p 1‖ :=
    not_eventually.mp (arc_varies hif hp 1)
  let F (u : Circle) := Function.update (y u) i (rotation 1 v (y u i))
  have hF : Continuous F := hcy.update i
    ((continuous_rotation 1 v).comp ((continuous_apply i).comp hcy))
  suffices F 1 ∈ K by simpa [F, hy] using this
  refine hK.mem_of_frequently_of_tendsto ((hfre.and_eventually hm).mono fun u hu ↦ ?_)
    hF.continuousAt
  refine right_single hs hn hh hK hT (hswing u) (arc_ne_zero hp u) (hr u)
    (by simp : i ∈ ({i, j} : Finset ι)) ?_ (.inl ?_) v
  · intro l hl hli
    simp only [Finset.mem_insert, Finset.mem_singleton, hli, false_or] at hl
    exact hl ▸ hu.2
  · intro he
    have he' := (sq_eq_sq₀ (norm_nonneg (p u)) (norm_nonneg (z i))).mp
      (add_right_cancel (he.trans hR.symm))
    exact hu.1 (by simp [p, show ‖rotation 1 u (z i)‖ = ‖z i‖ from he'])

private theorem release_vertical (hs : s ≠ 0) (hn : n ≠ 0) (hh : h ≠ 0)
    (hK : IsClosed K) (hL : MapsTo (fun y i ↦ twist 0 f (y i)) K K)
    (hT : MapsTo (fun y i ↦ twist 1 G (y i)) K K)
    (hcf : Continuous f) (hif : InjOn f (Ioi 0)) (hr : 0 < r)
    (hirr : Irrational (f r)) (hz : z ∈ K) (hd : Function.Injective z)
    (hrz : ∀ i, ‖z i‖ = r) (i : ι) (hi : z i = r * I) (v : Circle) :
    Function.update z i ((v : ℂ) * z i) ∈ K := by
  let := Fintype.ofFinite ι
  have hp : 1 < ‖z i - 1‖ := by
    have he : ‖z i - 1‖ ^ 2 = r ^ 2 + 1 := by
      rw [← normSq_eq_norm_sq, normSq_sub, normSq_one, normSq_eq_norm_sq, hrz,
        map_one, mul_one, hi, mul_I_re, ofReal_im]
      ring
    nlinarith [norm_nonneg (z i - 1)]
  have hS (t : ℝ) : (fun l ↦ exp (t * I) * z l) ∈ K := by
    simpa only [Circle.coe_exp] using common_left hK hL hz hrz hirr (Circle.exp t)
  refine left_of_right hK hL hcf hif hp ?_ v
  by_cases ho : r ^ 2 + 1 ≠ R ^ 2 ∨ ∀ j ∈ Finset.univ, j ≠ i → z j ≠ -z i
  · exact right_single hs hn hh hK hT (fun t ↦ by unfold swing; simpa using hS t)
      hr (fun l _ ↦ hrz l) (Finset.mem_univ i) (fun _ _ hl ↦ hd.ne hl) ho
  push Not at ho
  obtain ⟨hR, j, _, hji, hj⟩ := ho
  have hc : z j = conj (z i) := by rw [hj, hi]; simp
  exact free_pair hs hn hh hK hL hT hcf hif hji.symm (hd.ne hji) hc hp (by rw [hrz, hR])
    (right_opposite hs hn hh hK hT hS hr hrz hd hji.symm hj hR)

/-- Every single left rotation of distinct co-circular points lies in
the closed invariant set. This includes antipodes at the centered threshold. -/
theorem independent_left (hs : s ≠ 0) (hn : n ≠ 0) (hh : h ≠ 0)
    (hK : IsClosed K) (hL : MapsTo (fun y i ↦ twist 0 f (y i)) K K)
    (hT : MapsTo (fun y i ↦ twist 1 G (y i)) K K)
    (hcf : Continuous f) (hif : InjOn f (Ioi 0)) (hr : 0 < r)
    (hirr : Irrational (f r)) (hz : z ∈ K) (hd : Function.Injective z)
    (hrz : ∀ i, ‖z i‖ = r) (i : ι) (w : ℂ) (hw : ‖w‖ = r) :
    Function.update z i w ∈ K := by
  obtain ⟨u, hu⟩ := exists_rotation_eq_of_norm_sub_eq (c := 0) (z := z i) (w := r * I)
    (by simp [hrz, abs_of_pos hr])
  let x : ι → ℂ := fun j ↦ (u : ℂ) * z j
  have hi : x i = r * I := by simpa [rotation, x] using hu
  have hdx : Function.Injective x := fun _ _ he ↦ hd (mul_left_cancel₀ (Circle.coe_ne_zero u) he)
  have hrx (j) : ‖x j‖ = r := by simp [x, hrz]
  obtain ⟨v, hv⟩ := exists_rotation_eq_of_norm_sub_eq (c := 0) (z := x i) (w := (u : ℂ) * w)
    (by simp [hrx, hw])
  have h' := release_vertical hs hn hh hK hL hT hcf hif hr hirr
    (common_left hK hL hz hrz hirr u) hdx hrx i hi v
  have he : (v : ℂ) * x i = (u : ℂ) * w := by simpa [rotation] using hv
  change Function.update x i ((v : ℂ) * x i) ∈ K at h'
  rw [he] at h'
  have hy (j) : ‖Function.update x i ((u : ℂ) * w) j‖ = r := by
    by_cases hj : j = i <;> simp [hj, hrx, hw]
  convert common_left hK hL h' hy hirr u⁻¹ using 1
  funext j
  by_cases hj : j = i <;> simp [x, hj, Circle.coe_ne_zero]

end TDCSG.Smoothing.SigmoidPoles
