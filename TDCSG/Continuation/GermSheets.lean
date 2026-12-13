/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.GermCharts

/-!
# Open domains with discrete labels

The source projection of a disjoint union of open domains is locally a homeomorphism.
Over a locally path connected base it is a covering if and only if the set of
available labels is locally constant.
-/

@[expose] public section

open Set Topology Filter

namespace TDCSG.Continuation

variable {I X : Type*} [TopologicalSpace X]

/-- Each label has its own domain of definition. -/
abbrev Sheets (D : I → Set X) := Σ i, D i

namespace Sheets

/-- Forget the label. -/
def source (D : I → Set X) (e : Sheets D) : X := e.2.1

variable {D : I → Set X}

theorem localHomeomorph (ho : ∀ i, IsOpen (D i)) : IsLocalHomeomorph (source D) := by
  apply localHomeomorph_of_charts
  · exact continuous_sigma_iff.mpr fun _ ↦ continuous_subtype_val
  · exact isOpenMap_sigma.mpr fun i ↦ (ho i).isOpenMap_subtype_val
  · rintro ⟨i, z⟩
    refine ⟨range (Sigma.mk i), IsOpenEmbedding.sigmaMk.isOpen_range, ⟨z, rfl⟩, ?_⟩
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ h
    exact congrArg (Sigma.mk i) (Subtype.ext h)

theorem mem_of_joined (h : IsCoveringMap (source D)) {x y : X} (hxy : Joined x y)
    {i : I} (hx : x ∈ D i) : y ∈ D i := by
  let : TopologicalSpace I := ⊥
  let : DiscreteTopology I := ⟨rfl⟩
  have hc : Continuous (Sigma.fst : Sheets D → I) :=
    continuous_sigma_iff.mpr fun _ ↦ continuous_const
  obtain ⟨γ, hγ, h₀⟩ :=
    h.exists_path_lifts hxy.somePath.toContinuousMap ⟨i, x, hx⟩ hxy.somePath.source
  have h₁ : source D (γ 1) = y := (congrFun hγ 1).trans hxy.somePath.target
  have hi : (γ 1).1 = i := by
    have he := isPreconnected_univ.constant (hc.comp γ.continuous).continuousOn
      (mem_univ 1) (mem_univ 0)
    simpa [h₀] using he
  rw [← h₁, ← hi]
  exact (γ 1).2.2

theorem covering_iff [LocallyPathConnectedSpace X] (ho : ∀ i, IsOpen (D i)) :
    IsCoveringMap (source D) ↔ ∀ x, ∀ᶠ y in 𝓝 x, ∀ i, y ∈ D i ↔ x ∈ D i := by
  constructor
  · intro h x
    filter_upwards [(IsOpen.pathComponent x).mem_nhds (mem_pathComponent_self x)] with y hy i
    have hj := mem_pathComponent_iff.mp hy
    exact ⟨mem_of_joined h hj.symm, mem_of_joined h hj⟩
  intro h x
  obtain ⟨U, hu, hU, hx⟩ := mem_nhds_iff.mp (h x)
  let : TopologicalSpace I := ⊥
  let : DiscreteTopology I := ⟨rfl⟩
  let s : {i // x ∈ D i} → U → Sheets D := fun i z ↦
    ⟨i.1, z.1, (hu z.2 i.1).mpr i.2⟩
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage
    (I := {i // x ∈ D i})
  refine evenlyCovered_of_sections (localHomeomorph ho) hU hx s ?_ (fun _ _ ↦ rfl) ?_ ?_
  · intro i
    exact continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _)
  · exact fun _ _ _ h ↦ Subtype.ext (congrArg Sigma.fst h)
  · rintro ⟨i, z⟩ hz
    exact ⟨⟨i, (hu hz i).mp z.2⟩, rfl⟩

end Sheets

end TDCSG.Continuation
