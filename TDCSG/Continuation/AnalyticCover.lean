/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.AnalyticSpace

/-!
# Analytic sections and monodromy

On an open family of function elements, a common connected neighborhood over which
every element extends gives an evenly covered neighborhood. A covering over a simply
connected open set gives a unique continuous section through any chosen element.
-/

@[expose] public section

open Set Topology

namespace TDCSG.Continuation

/-- A connected neighborhood is evenly covered when every point above it lies on
some section defined on the whole neighborhood. -/
theorem evenlyCovered_of_extensions {E X : Type*} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace X] {p : E → X} (hp : IsLocalHomeomorph p)
    {U : Set X} (hu : IsOpen U) (hc : IsPreconnected U) {x : X} (hx : x ∈ U)
    (h : ∀ (e : E) (z : U), p e = z → ∃ s : U → E, Continuous s ∧ p ∘ s = Subtype.val ∧ s z = e) :
    IsEvenlyCovered p x (p ⁻¹' {x}) := by
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hc
  let : DiscreteTopology (p ⁻¹' {x}) :=
    ((hp.isLocalHomeomorphOn.mono (subset_univ _)).isDiscrete_of_image
      (((subsingleton_singleton (a := x)).anti (image_preimage_subset _ _)).isDiscrete)).to_subtype
  have h' (i : p ⁻¹' {x}) := h i ⟨x, hx⟩ i.2
  choose s hs he hi using h'
  have huniq {g₁ g₂ : U → E} := (T2Space.isSeparatedMap p).eq_of_comp_eq hp.isLocallyInjective
    (g₁ := g₁) (g₂ := g₂)
  refine evenlyCovered_of_sections hp hu hx s hs (fun i z ↦ congrFun (he i) z) ?_ ?_
  · intro z i j hij
    have heq := huniq (hs i) (hs j) ((he i).trans (he j).symm) z hij
    exact Subtype.ext ((hi i).symm.trans ((congrFun heq _).trans (hi j)))
  · intro e hz
    obtain ⟨t, ht, hpt, hte⟩ := h e ⟨p e, hz⟩ rfl
    let i : p ⁻¹' {x} := ⟨t ⟨x, hx⟩, congrFun hpt ⟨x, hx⟩⟩
    have heq := huniq (hs i) ht ((he i).trans hpt.symm) ⟨x, hx⟩ (hi i)
    exact ⟨i, (congrFun heq _).trans hte⟩

namespace Element

variable {S : Set Element} {D : Set ℂ}

/-- Every element above the indicated neighborhood admits an analytic representative
on the entire neighborhood whose elements all belong to the family. -/
def ExtendsOver (S : Set Element) (U : Set ℂ) : Prop :=
  ∀ e ∈ S, ∀ h : e.base ∈ U, ∃ (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f U),
    sectionOf hf ⟨e.base, h⟩ = e ∧ ∀ z, sectionOf hf z ∈ S

/-- A common extension neighborhood for all local branches gives a covering. -/
theorem covering_of_extendsOver (hs : IsOpen S)
    (h : ∀ x ∈ D, ∃ U, IsOpen U ∧ IsPreconnected U ∧ x ∈ U ∧ ExtendsOver S U) :
    IsCoveringMapOn (S.domRestrict base) D := by
  intro x hx
  obtain ⟨U, hu, hc, hxu, he⟩ := h x hx
  have hp : IsLocalHomeomorph (S.domRestrict base) :=
    base_localHomeomorph.comp hs.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  apply evenlyCovered_of_extensions hp hu hc hxu
  rintro ⟨e, he'⟩ ⟨z, hz⟩ heq
  change e.base = z at heq
  subst z
  obtain ⟨f, hf, h₁, h₂⟩ := he e he' hz
  exact ⟨fun w ↦ ⟨sectionOf hf w, h₂ w⟩, (continuous_sectionOf hf).subtype_mk _,
    rfl, Subtype.ext h₁⟩

/-- The simply connected case of monodromy for a family of analytic elements. -/
theorem unique_section [SimplyConnectedSpace D] (hd : IsOpen D)
    (hc : IsCoveringMapOn (S.domRestrict base) D) (e : S) (he : e.val.base ∈ D) :
    ∃! s : C(D, S), s ⟨e.val.base, he⟩ = e ∧ S.domRestrict base ∘ s = Subtype.val := by
  let : LocallyPathConnectedSpace D := hd.locallyPathConnectedSpace
  exact hc.existsUnique_continuousMap_lifts ⟨Subtype.val, continuous_subtype_val⟩
    (a₀ := ⟨e.val.base, he⟩) (e₀ := e) rfl (fun a ↦ a.2)

/-- Uniqueness holds along a path regardless of whether all paths lift. -/
theorem lift_unique {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {s t : A → Element} (hs : Continuous s) (ht : Continuous t) (h : base ∘ s = base ∘ t)
    {a : A} (ha : s a = t a) : s = t :=
  (T2Space.isSeparatedMap base).eq_of_comp_eq base_localHomeomorph.isLocallyInjective hs ht h a ha

/-- Continuation of an entire function along an ordinary plane loop returns to the
initial element, with no affine coordinate change. -/
theorem entire_loop {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f univ)
    (γ : C(unitInterval, ℂ)) (hγ : γ 1 = γ 0) (s : C(unitInterval, Element))
    (hs : base ∘ s = γ) (h₀ : s 0 = of (hf _ (mem_univ (γ 0)))) : s 1 = s 0 := by
  let t : unitInterval → Element := fun a ↦ sectionOf hf ⟨γ a, mem_univ _⟩
  have ht : Continuous t :=
    (continuous_sectionOf hf).comp (γ.continuous.subtype_mk (fun _ ↦ mem_univ _))
  have he : ⇑s = t := lift_unique s.continuous ht hs (a := 0) h₀
  rw [he]
  exact congrArg (sectionOf hf) (Subtype.ext hγ)

end Element

end TDCSG.Continuation
