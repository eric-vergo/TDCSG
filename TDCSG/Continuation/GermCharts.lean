/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Topology.Homotopy.Lifting

/-!
# Local charts and covering maps from sections

A continuous open projection is locally a homeomorphism if its local sections have
open images covering the total space. A single neighborhood on which a family of
sections enumerates each fiber without repetition is evenly covered.
-/

@[expose] public section

open Set Topology

namespace TDCSG.Continuation

variable {E X I : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

theorem localHomeomorph_of_charts (hc : Continuous p) (ho : IsOpenMap p)
    (h : ∀ e, ∃ V : Set E, IsOpen V ∧ e ∈ V ∧ InjOn p V) : IsLocalHomeomorph p := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro e
  obtain ⟨V, hv, he, hinj⟩ := h e
  exact ⟨V, hv.mem_nhds he, .of_continuous_injective_isOpenMap
    (hc.comp continuous_subtype_val) (fun a b hab ↦ Subtype.ext (hinj a.2 b.2 hab))
    (ho.comp hv.isOpenMap_subtype_val)⟩

theorem evenlyCovered_of_sections [TopologicalSpace I] [DiscreteTopology I]
    (hp : IsLocalHomeomorph p) {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U)
    (s : I → U → E) (hc : ∀ i, Continuous (s i)) (hs : ∀ i z, p (s i z) = z)
    (hi : ∀ z, Function.Injective (fun i ↦ s i z))
    (he : ∀ e (h : p e ∈ U), ∃ i, s i ⟨p e, h⟩ = e) :
    IsEvenlyCovered p x I := by
  let F : U × I → p ⁻¹' U := fun ⟨z, i⟩ ↦ ⟨s i z, show p (s i z) ∈ U by rw [hs]; exact z.2⟩
  have hb : Function.Bijective F := by
    constructor
    · rintro ⟨z, i⟩ ⟨w, j⟩ h
      have heq : s i z = s j w := congrArg Subtype.val h
      have : z = w := Subtype.ext ((hs i z).symm.trans ((congrArg p heq).trans (hs j w)))
      subst w
      exact Prod.ext rfl (hi z heq)
    · rintro ⟨e, h⟩
      obtain ⟨i, hi'⟩ := he e h
      exact ⟨(⟨p e, h⟩, i), Subtype.ext hi'⟩
  have hc' : Continuous F := continuous_prod_of_discrete_right.mpr fun i ↦
    (hc i).subtype_mk _
  have ho' : IsOpenMap F := by
    refine isOpenMap_prod_of_discrete_right.mpr fun i ↦ IsOpenMap.subtype_mk ?_ _
    have hsec : p ∘ s i = Subtype.val := funext (hs i)
    exact (hp.isOpenEmbedding_of_comp (hsec.symm ▸ hU.isOpenEmbedding_subtypeVal) (hc i)).isOpenMap
  let H := (Equiv.ofBijective F hb).toHomeomorphOfContinuousOpen hc' ho'
  refine ⟨inferInstance, U, hx, hU, hU.preimage hp.continuous, H.symm, ?_⟩
  intro e
  obtain ⟨⟨z, i⟩, rfl⟩ := H.surjective e
  rw [H.symm_apply_apply]
  exact (hs i z).symm

end TDCSG.Continuation
