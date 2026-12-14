/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.MinimalStrict
public import TDCSG.Supercritical.Obstructions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Propagation of linear constraints by strict turns

A finite-dimensional field intertwines the two disk turns with two linear maps.
If the strict orbit of every open seed outside a finite set is dense, both maps fix
every field value on this punctured union. Neither measurability nor invertibility
of the target maps is required.
-/

public section

open Set Metric TDCSG.CriticalRadius TDCSG.Supercritical

namespace TDCSG

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {n : ℕ} {r : ℝ} {F : ℂ → V} {Ω : Set ℂ}

private theorem propagate_minimum (hn : n ≠ 0)
    (hF : ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ), ∃ A : V →ₗ[ℂ] V,
      ∀ x, F (diskPerm n c r x) = A (F x))
    (D : Submodule ℂ V) {y : ℂ} (hy : y ∈ interior (F ⁻¹' D)) :
    strictOrbit n r y ⊆ {x | ∃ W : Submodule ℂ V,
      Module.finrank ℂ W ≤ Module.finrank ℂ D ∧ x ∈ interior (F ⁻¹' W)} := by
  refine strictOrbit_subset_of_rotation hn ?_ ⟨D, le_rfl, hy⟩
  rintro x ⟨W, hW, hx⟩ c hc hxc
  obtain ⟨A, hA⟩ := hF c hc
  have ho : IsOpenMap (rotation n c) := (rotationIsometry n c).toHomeomorph.isOpenMap
  refine ⟨W.map A, (Submodule.finrank_map_le A W).trans hW, ?_⟩
  refine interior_maximal ?_ (ho _ (isOpen_interior.inter isOpen_ball))
    (mem_image_of_mem _ ⟨hx, hxc⟩)
  rintro _ ⟨z, ⟨hz, hzc⟩, rfl⟩
  refine ⟨F z, show z ∈ F ⁻¹' W from interior_subset hz, ?_⟩
  rw [← hA, diskPerm_apply, diskRotation_of_mem (ball_subset_closedBall hzc)]

/-- A linear constraint holding on a nonempty open patch holds throughout a connected
open region of strict density. Choose a subspace of least dimension on a patch and
propagate it by going from a point of the patch back to the given seed. -/
theorem mem_of_strict_dense (hn : n ≠ 0) (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (hd : ∀ x ∈ Ω, Ω ⊆ closure (strictOrbit n r x))
    (hF : ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ), ∃ A : V →ₗ[ℂ] V,
      ∀ x, F (diskPerm n c r x) = A (F x))
    (L : Submodule ℂ V) (hL : (Ω ∩ interior (F ⁻¹' L)).Nonempty) :
    ∀ x ∈ Ω, F x ∈ L := by
  let P (W : Submodule ℂ V) := Ω ∩ interior (F ⁻¹' W)
  have op (W) : IsOpen (P W) := ho.inter isOpen_interior
  let dims := {d : ℕ | ∃ W : Submodule ℂ V, (P W).Nonempty ∧ Module.finrank ℂ W = d}
  obtain ⟨D, ⟨y, hy⟩, hD⟩ := Nat.sInf_mem (show dims.Nonempty from ⟨_, L, hL, rfl⟩)
  have hmin (W : Submodule ℂ V) (h : (P W).Nonempty) :
      Module.finrank ℂ D ≤ Module.finrank ℂ W :=
    hD.trans_le (Nat.sInf_le (show Module.finrank ℂ W ∈ dims from ⟨W, h, rfl⟩))
  have hsub : Ω ⊆ P D := by
    apply hc.subset_of_closure_inter_subset (op D) ⟨y, hy.1, hy⟩
    rintro x ⟨hx, hxΩ⟩
    obtain ⟨z, hz, hzx⟩ := _root_.mem_closure_iff.mp (hd x hxΩ hy.1) (P D) (op D) hy
    obtain ⟨W, hW, hxW⟩ := propagate_minimum hn hF D hz.2 (mem_strictOrbit_comm.mp hzx)
    obtain ⟨w, hw, hwD⟩ := _root_.mem_closure_iff.mp hx (P W) (op W) ⟨hxΩ, hxW⟩
    have hw' : w ∈ P (W ⊓ D) := by
      change w ∈ Ω ∩ interior ((F ⁻¹' W) ∩ (F ⁻¹' D))
      rw [interior_inter]
      exact ⟨hw.1, hw.2, hwD.2⟩
    have hle : W ≤ D := by
      have he := Submodule.eq_of_le_of_finrank_le inf_le_left (hW.trans (hmin _ ⟨w, hw'⟩))
      exact inf_eq_left.mp he
    exact ⟨hxΩ, interior_mono (preimage_mono hle) hxW⟩
  obtain ⟨z, hz, hzL⟩ := hL
  have hz' : z ∈ P (D ⊓ L) := by
    change z ∈ Ω ∩ interior ((F ⁻¹' D) ∩ (F ⁻¹' L))
    rw [interior_inter]
    exact ⟨hz, (hsub hz).2, hzL⟩
  have hle : D ≤ L :=
    inf_eq_left.mp (Submodule.eq_of_le_of_finrank_le inf_le_left (hmin _ ⟨z, hz'⟩))
  exact fun x hx ↦ hle (show x ∈ F ⁻¹' D from interior_subset (hsub hx).2)

private theorem punctured_ball_preconnected (hr : 0 < r) {s : Set ℂ} (hs : s.Finite)
    (c : ℂ) : IsPreconnected (ball c r \ s) := by
  let e : OpenPartialHomeomorph ℂ ℂ := .univBall c r
  have he : e.source = univ := OpenPartialHomeomorph.univBall_source c r
  have ht : e.target = ball c r := OpenPartialHomeomorph.univBall_target c hr
  have hi : Function.Injective e := injOn_univ.mp (he ▸ e.injOn)
  have h := (hs.preimage hi.injOn).countable.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  have him : e '' (e ⁻¹' s)ᶜ = ball c r \ s := by
    rw [← ht]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨e.map_source (he.symm.subset (mem_univ y)), hy⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨e.symm x, fun h ↦ hx' ((e.right_inv hx) ▸ (show e (e.symm x) ∈ s from h)),
        e.right_inv hx⟩
  rw [← him]
  exact h.isPreconnected.image _ (OpenPartialHomeomorph.continuous_univBall c r).continuousOn

private theorem punctured_union_preconnected (hr : 1 < r) {s : Set ℂ} (hs : s.Finite) :
    IsPreconnected (openUnion r \ s) := by
  have h0 : (0 : ℂ) ∈ ball leftCenter r ∩ ball rightCenter r := by
    simpa [leftCenter, rightCenter] using hr
  obtain ⟨z, ⟨hl, hu⟩, hz⟩ := (hs.countable.dense_compl ℝ).inter_open_nonempty _
    (isOpen_ball.inter isOpen_ball) ⟨0, h0⟩
  rw [openUnion, union_sdiff_distrib]
  have h := punctured_ball_preconnected (zero_lt_one.trans hr) hs
  exact IsPreconnected.union z ⟨hl, hz⟩ ⟨hu, hz⟩ (h _) (h _)

private theorem inactive_patch (hr : 1 < r) {c : ℂ}
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
    (openUnion r \ closedBall c r).Nonempty := by
  have hin : (r : ℂ) ∈ ball rightCenter r := by
    rw [mem_ball, rightCenter, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hr.le)]
    linarith
  have hout : (r : ℂ) ∉ closedBall leftCenter r := by
    rw [mem_closedBall, leftCenter, dist_eq_norm, sub_neg_eq_add, ← Complex.ofReal_one,
      ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  rcases hc with rfl | rfl
  · exact ⟨_, .inr hin, hout⟩
  · refine ⟨-(r : ℂ), .inl ?_, ?_⟩
    · simpa only [mem_ball, leftCenter, rightCenter, dist_neg_neg] using hin
    · rwa [mem_closedBall, rightCenter, ← neg_neg (1 : ℂ), dist_neg_neg]

/-- A finite set of exceptions to strict density is harmless. Each turn acts trivially
on the values taken away from the exceptions, since it is inactive on an open patch. -/
theorem invariant_of_strict_dense (hn : n ≠ 0) (hr : 1 < r) {s : Set ℂ} (hs : s.Finite)
    (hd : ∀ x ∈ openUnion r \ s, closedUnion r ⊆ closure (strictOrbit n r x))
    (hF : ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ), ∃ A : V →ₗ[ℂ] V,
      ∀ x, F (diskPerm n c r x) = A (F x)) {c : ℂ}
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) {x : ℂ} (hx : x ∈ openUnion r \ s) :
    F (diskPerm n c r x) = F x := by
  have ho : IsOpen (openUnion r) := isOpen_ball.union isOpen_ball
  obtain ⟨A, hA⟩ := hF c hc
  rw [hA]
  apply (LinearMap.mem_eqLocus (f := A) (g := LinearMap.id)).mp
  refine mem_of_strict_dense hn (ho.sdiff hs.isClosed) (punctured_union_preconnected hr hs)
    (fun z hz ↦ sdiff_subset.trans ((openUnion_subset_closedUnion _).trans (hd z hz)))
    hF _ ?_ x hx
  obtain ⟨z, ⟨hz, hz'⟩, hzs⟩ := (hs.countable.dense_compl ℝ).inter_open_nonempty _
    (ho.sdiff isClosed_closedBall) (inactive_patch hr hc)
  refine ⟨z, ⟨hz, hzs⟩, interior_maximal ?_ isClosed_closedBall.isOpen_compl hz'⟩
  intro w hw
  apply LinearMap.mem_eqLocus.mpr
  rw [← hA, diskPerm_apply, diskRotation_of_notMem hw, LinearMap.id_apply]

end TDCSG
