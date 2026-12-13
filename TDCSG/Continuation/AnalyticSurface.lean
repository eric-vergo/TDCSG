/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.AnalyticCountable
public import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Real.Cardinality

/-!
# Riemann surfaces of analytic elements

Use the base projection as each chart, on a neighborhood where it is a homeomorphism.
All coordinate changes are restrictions of the identity. Every connected open family
has a countable base, whereas the full space is not even separable.
-/

@[expose] public section

open Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace TDCSG.Continuation.Element

noncomputable instance : ChartedSpace ℂ Element where
  atlas := {e | base = ⇑e}
  chartAt x := (base_localHomeomorph x).choose
  mem_chart_source x := (base_localHomeomorph x).choose_spec.1
  chart_mem_atlas x := (base_localHomeomorph x).choose_spec.2

theorem chartAt_eq_base (x : Element) : ⇑(chartAt ℂ x) = base :=
  (base_localHomeomorph x).choose_spec.2.symm

theorem transition_eq_id {e e' : OpenPartialHomeomorph Element ℂ}
    (he : e ∈ atlas ℂ Element) (he' : e' ∈ atlas ℂ Element) :
    EqOn (e.symm.trans e') id (e.symm.trans e').source := by
  intro z hz
  have h : ⇑e' = ⇑e := (show base = ⇑e' from he').symm.trans he
  change e' (e.symm z) = z
  rw [h]
  exact e.right_inv hz.1

instance : IsManifold 𝓘(ℂ, ℂ) ω Element := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  refine contDiff_id.contDiffOn.congr ?_
  intro z hz
  exact transition_eq_id he he' hz.1

/-- Every connected open family is a Hausdorff second-countable analytic complex
manifold of dimension one. -/
theorem riemannSurface (S : Opens Element) (hs : IsConnected (S : Set Element)) :
    ConnectedSpace S ∧ T2Space S ∧ SecondCountableTopology S ∧ IsManifold 𝓘(ℂ, ℂ) ω S := by
  let : ConnectedSpace S := isConnected_iff_connectedSpace.mp hs
  have hp : IsLocalHomeomorph (base ∘ (Subtype.val : S → Element)) :=
    base_localHomeomorph.comp S.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  exact ⟨inferInstance, inferInstance, secondCountable_of_localHomeomorph hp, inferInstance⟩

theorem not_separable : ¬SeparableSpace Element := by
  intro h
  let W (c : ℝ) := sheet (fun _ ↦ (c : ℂ)) univ
  have hd : (univ : Set ℝ).PairwiseDisjoint W := by
    intro c _ d _ hne
    rw [Function.onFun, disjoint_left]
    rintro e ⟨_, hc, he⟩ ⟨_, hd, he'⟩
    exact hne (Complex.ofReal_injective (HolGerm.of_eq_iff.mp (he.symm.trans he')).eq_of_nhds)
  have hc := hd.countable_of_isOpen (fun c _ ↦ isOpen_sheet _ isOpen_univ)
    (fun c _ ↦ ⟨of (analyticAt_const (v := (c : ℂ)) (x := (0 : ℂ))),
      mem_univ _, analyticAt_const, rfl⟩)
  exact not_countable_univ hc

theorem not_secondCountable : ¬SecondCountableTopology Element := fun _ ↦
  not_separable inferInstance

/-- The connected family of elements containing a given germ. -/
def surface (e : Element) : Opens Element :=
  let : LocallyConnectedSpace Element := ChartedSpace.locallyConnectedSpace ℂ Element
  ⟨connectedComponent e, isOpen_connectedComponent⟩

theorem surface_spec (e : Element) :
    ConnectedSpace (surface e) ∧ T2Space (surface e) ∧ SecondCountableTopology (surface e) ∧
      IsManifold 𝓘(ℂ, ℂ) ω (surface e) :=
  riemannSurface _ isConnected_connectedComponent

end TDCSG.Continuation.Element
