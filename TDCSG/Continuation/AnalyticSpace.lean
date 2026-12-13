/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.Germ
public import TDCSG.Continuation.GermCharts
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The space of holomorphic function elements

An open set contains, along with each germ, the nearby germs of any representative.
The projection to the plane is a local homeomorphism. The identity theorem separates
distinct germs at the same point, giving a Hausdorff space and uniqueness of lifts.
-/

@[expose] public section

open Filter Metric Set Topology

namespace TDCSG.Continuation

noncomputable section

/-- A holomorphic germ with its base point. -/
structure Element where
  base : ℂ
  germ : HolGerm base

namespace Element

variable {x : ℂ} {f g : ℂ → ℂ} {U : Set ℂ}

/-- The function element represented by a function analytic at this point. -/
def of (hf : AnalyticAt ℂ f x) : Element := ⟨x, .of hf⟩

theorem of_eq_iff {hf : AnalyticAt ℂ f x} {hg : AnalyticAt ℂ g x} :
    of hf = of hg ↔ f =ᶠ[𝓝 x] g := by
  rw [of, of, Element.mk.injEq, heq_eq_eq, HolGerm.of_eq_iff]
  simp

instance : TopologicalSpace Element where
  IsOpen W := ∀ (f : ℂ → ℂ) (x : ℂ) (hf : AnalyticAt ℂ f x), of hf ∈ W →
    ∀ᶠ z in 𝓝 x, ∀ hz : AnalyticAt ℂ f z, of hz ∈ W
  isOpen_univ := fun _ _ _ _ ↦ Eventually.of_forall fun _ _ ↦ mem_univ _
  isOpen_inter := by
    intro W V hw hv f x hf h
    exact ((hw f x hf h.1).and (hv f x hf h.2)).mono fun _ h' hz ↦ ⟨h'.1 hz, h'.2 hz⟩
  isOpen_sUnion := by
    rintro S hs f x hf ⟨W, hw, h⟩
    exact (hs W hw f x hf h).mono fun z hz h' ↦ mem_sUnion.mpr ⟨W, hw, hz h'⟩

/-- The sheet over `U` given by a single analytic representative. -/
def sheet (f : ℂ → ℂ) (U : Set ℂ) : Set Element :=
  {e | e.base ∈ U ∧ ∃ hf : AnalyticAt ℂ f e.base, e.germ = .of hf}

theorem isOpen_sheet (f : ℂ → ℂ) (hu : IsOpen U) : IsOpen (sheet f U) := by
  rintro g x hg ⟨hx, hf, he⟩
  have he' : g =ᶠ[𝓝 x] f := (HolGerm.of_eq_iff (hf := hg) (hg := hf)).mp he
  filter_upwards [hu.eventually_mem hx, he'.eventuallyEq_nhds] with z hz hgz hz'
  exact ⟨hz, hz'.congr hgz, (HolGerm.of_eq_iff (hf := hz') (hg := hz'.congr hgz)).mpr hgz⟩

theorem continuous_base : Continuous base := by
  rw [continuous_def]
  intro U hu f x hf hx
  exact (hu.eventually_mem hx).mono fun _ hz _ ↦ hz

theorem isOpenMap_base : IsOpenMap base := by
  intro W hw
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨⟨x, p⟩, hp, rfl⟩
  obtain ⟨f, hf, rfl⟩ := p.exists_rep
  filter_upwards [hf.eventually_analyticAt, hw f x hf hp] with z hz he
  exact ⟨of hz, he hz, rfl⟩

theorem base_localHomeomorph : IsLocalHomeomorph base := by
  apply localHomeomorph_of_charts continuous_base isOpenMap_base
  rintro ⟨x, p⟩
  obtain ⟨f, hf, rfl⟩ := p.exists_rep
  refine ⟨sheet f univ, isOpen_sheet f isOpen_univ, ⟨mem_univ _, hf, rfl⟩, ?_⟩
  rintro ⟨y, q⟩ ⟨_, hy, he⟩ ⟨z, t⟩ ⟨_, hz, ht⟩ h
  change y = z at h
  subst z
  exact congrArg (Element.mk y) (he.trans ht.symm)

/-- A holomorphic function defines a section on its domain. -/
def sectionOf (hf : AnalyticOnNhd ℂ f U) (z : U) : Element := of (hf z.1 z.2)

theorem continuous_sectionOf (hf : AnalyticOnNhd ℂ f U) : Continuous (sectionOf hf) := by
  rw [continuous_def]
  intro W hw
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have h : Tendsto (Subtype.val : U → ℂ) (𝓝 z) (𝓝 z.1) := continuous_subtype_val.continuousAt
  exact (h.eventually (hw f z.1 (hf _ z.2) hz)).mono fun w hw' ↦ hw' (hf w.1 w.2)

theorem sectionOf_openEmbedding (hf : AnalyticOnNhd ℂ f U) (hu : IsOpen U) :
    IsOpenEmbedding (sectionOf hf) :=
  base_localHomeomorph.isOpenEmbedding_of_comp hu.isOpenEmbedding_subtypeVal
    (continuous_sectionOf hf)

instance : T2Space Element := by
  constructor
  rintro ⟨x, p⟩ ⟨y, q⟩ h
  by_cases he : x = y
  · subst y
    obtain ⟨f, hf, rfl⟩ := p.exists_rep
    obtain ⟨g, hg, rfl⟩ := q.exists_rep
    obtain ⟨d, hd, hfg⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and
      hg.eventually_analyticAt)
    have hf' : AnalyticOnNhd ℂ f (ball x d) := fun _ hz ↦ (hfg hz).1
    have hg' : AnalyticOnNhd ℂ g (ball x d) := fun _ hz ↦ (hfg hz).2
    refine ⟨sheet f (ball x d), sheet g (ball x d), isOpen_sheet _ isOpen_ball,
      isOpen_sheet _ isOpen_ball, ⟨mem_ball_self hd, hf, rfl⟩, ⟨mem_ball_self hd, hg, rfl⟩,
      disjoint_left.mpr ?_⟩
    rintro e ⟨hz, h₁, he₁⟩ ⟨_, h₂, he₂⟩
    have heq := hf'.eqOn_of_preconnected_of_eventuallyEq hg' (convex_ball _ _).isPreconnected
      hz (HolGerm.of_eq_iff.mp (he₁.symm.trans he₂))
    exact h (of_eq_iff.mpr (heq.eventuallyEq_of_mem (ball_mem_nhds _ hd)))
  · obtain ⟨U, V, hu, hv, hx, hy, hd⟩ := t2_separation he
    exact ⟨base ⁻¹' U, base ⁻¹' V, hu.preimage continuous_base, hv.preimage continuous_base,
      hx, hy, hd.preimage base⟩

end Element

end

end TDCSG.Continuation
