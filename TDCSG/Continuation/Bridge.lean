/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.AnalyticSection
public import TDCSG.Continuation.AnalyticHull
public import TDCSG.Continuation.FullClassification
public import TDCSG.Continuation.GermFiveExit
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Analytic paths of motion germs

An analytic continuation is a continuous path of function elements. For a germ of
a motion, keeping the base and value inside the open union suffices for continuation
in the hull. The corresponding assertion for strict words characterizes fullness.
-/

@[expose] public section

open Metric Set TDCSG.Supercritical TDCSG.CriticalRadius TDCSG.Letter
open scoped Real

namespace TDCSG.Continuation

noncomputable section

variable {n : ℕ} {r : ℝ} {g : ℂ → ℂ} {x y : ℂ}

/-- The whole germ, including its base, is realized by a strict word. -/
def Element.Strict (n : ℕ) (r : ℝ) (e : Element) : Prop :=
  ∃ g, ∃ h : e.base ∈ strictDomain n r g, e = Element.of ((Hull.strict h).analyticAt e.base)

/-- Both projections of the graph stay inside the open union. -/
def Inside (r : ℝ) (s : C(unitInterval, Element)) : Prop :=
  ∀ t, (s t).base ∈ openUnion r ∧ (s t).value ∈ openUnion r

/-- Analytic continuation preserves strict realizability as long as both endpoints
of the motion stay inside the open union. -/
def PathFull (n : ℕ) (r : ℝ) : Prop :=
  ∀ s : C(unitInterval, Element), Inside r s → (s 0).Strict n r → ∀ t, (s t).Strict n r

/-- Lift an arbitrary plane path by an entire function. -/
def Element.entirePath (hg : ∀ z, AnalyticAt ℂ g z) (γ : C(unitInterval, ℂ)) :
    C(unitInterval, Element) where
  toFun t := Element.of (hg (γ t))
  continuous_toFun := (Element.continuous_sectionOf
    (show AnalyticOnNhd ℂ g univ from fun z _ ↦ hg z)).comp
      (γ.continuous.subtype_mk (fun _ ↦ mem_univ _))

theorem Element.strict_of_iff (hg : ∀ z, AnalyticAt ℂ g z) :
    (Element.of (hg x)).Strict n r ↔ x ∈ strictDomain n r g := by
  refine ⟨?_, fun h ↦ ⟨g, h, rfl⟩⟩
  rintro ⟨f, h, he⟩
  have ha : AnalyticOnNhd ℂ g univ := fun z _ ↦ hg z
  have hb : AnalyticOnNhd ℂ f univ := fun z _ ↦ (Hull.strict h).analyticAt z
  have hgf := ha.eq_of_eventuallyEq hb (Element.of_eq_iff.mp he)
  subst f
  exact h

theorem Element.entire_unique (hg : ∀ z, AnalyticAt ℂ g z) (s : C(unitInterval, Element))
    (h : s 0 = Element.of (hg (s 0).base)) (t : unitInterval) :
    s t = Element.of (hg (s t).base) := by
  let γ : C(unitInterval, ℂ) := ⟨Element.base ∘ s, Element.continuous_base.comp s.continuous⟩
  exact congrFun (Element.lift_unique s.continuous (Element.entirePath hg γ).continuous
    rfl (a := 0) h) t

private theorem overlap_open (hg : Continuous g) (r : ℝ) :
    IsOpen (openUnion r ∩ g ⁻¹' openUnion r) :=
  have ho : IsOpen (openUnion r) := isOpen_ball.union isOpen_ball
  ho.inter (ho.preimage hg)

theorem Hull.along (h : Hull n r g x) {U : Set ℂ} (hc : IsPreconnected U)
    (hu : U ⊆ openUnion r ∩ g ⁻¹' openUnion r) (hx : x ∈ U) (hy : y ∈ U) :
    Hull n r g y := by
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun z ↦ (h.analyticAt z).continuousAt
  exact h.extend (overlap_open hg r).connectedComponentIn isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ x) (mem_connectedComponentIn (hu hx))
    (hc.subset_connectedComponentIn hx hu hy)

/-- Along any analytic lift from a motion germ, the label is fixed and belongs
to the hull at every base point. -/
theorem Hull.continue_path (s : C(unitInterval, Element)) (hi : Inside r s)
    (h : Hull n r g (s 0).base) (he : s 0 = Element.of (h.analyticAt (s 0).base))
    (t : unitInterval) :
    s t = Element.of (h.analyticAt (s t).base) ∧ Hull n r g (s t).base := by
  have hs := Element.entire_unique h.analyticAt s he
  refine ⟨hs t, h.along (isPreconnected_range (Element.continuous_base.comp s.continuous))
    ?_ (mem_range_self 0) (mem_range_self t)⟩
  rintro _ ⟨u, rfl⟩
  exact ⟨(hi u).1, by have hv := (hi u).2; rw [hs u] at hv; exact hv⟩

theorem pathFull_iff_full : PathFull n r ↔ Full n r := by
  constructor
  · rintro hp g U hu hc ⟨x, hx, h⟩ y hy
    have ho := overlap_open (isometry_of_strictDomain ⟨x, h⟩).continuous r
    have hs := hc.subset_connectedComponentIn hx hu
    have hj := ho.connectedComponentIn.isConnected_iff_isPathConnected.mp
      ⟨⟨x, hs hx⟩, isPreconnected_connectedComponentIn⟩
    obtain ⟨γ, hγ⟩ := hj.joinedIn x (hs hx) y (hs hy)
    let hg := (Hull.strict h).analyticAt
    have hi : Inside r (Element.entirePath hg γ.toContinuousMap) :=
      fun t ↦ connectedComponentIn_subset _ x (hγ t)
    have h₀ : γ 0 ∈ strictDomain n r g := γ.source.symm ▸ h
    have h₁ : γ 1 ∈ strictDomain n r g :=
      (Element.strict_of_iff hg).mp (hp _ hi ((Element.strict_of_iff hg).mpr h₀) 1)
    rwa [γ.target] at h₁
  · rintro hf s hi ⟨g, h, he⟩ t
    have hs := Element.entire_unique (Hull.strict h).analyticAt s he
    refine ⟨g, hf g _ ?_ (isPreconnected_range (Element.continuous_base.comp s.continuous))
      ⟨_, mem_range_self 0, h⟩ (mem_range_self t), hs t⟩
    rintro _ ⟨u, rfl⟩
    exact ⟨(hi u).1, by have hv := (hi u).2; rw [hs u] at hv; exact hv⟩

theorem pathFull_iff (h : Admissible n n) :
    PathFull n r ↔ r ≤ (Real.cos (π / n))⁻¹ ∨ superRadius n n < r :=
  pathFull_iff_full.trans (full_iff h)

theorem pathFull_five_iff :
    PathFull 5 r ↔ r ≤ √5 - 1 ∨ 2 * √(4 - √5) < r :=
  pathFull_iff_full.trans full_five_iff

local notation "S" => necklaceRadius 5

/-- The exit turn continues inside the overlap to the necklace contact, where
even an alternative word with the same germ would fail to be strict. -/
theorem five_exit_path :
    ∃ s : C(unitInterval, Element), Inside S s ∧ (s 0).Strict 5 S ∧
      (s 1).base = fiveContact ∧ ¬(s 1).Strict 5 S ∧
      ∀ t, Hull 5 S (a.glob 5) (s t).base ∧ (s t).value = a.glob 5 (s t).base := by
  let U := openUnion S ∩ a.glob 5 ⁻¹' openUnion S
  have hx : fiveContact ∈ U :=
    ⟨fiveNecklace_subset_openUnion fiveContact_mem, five_exit_mem_openUnion⟩
  have hn : (strictDomain 5 S (a.glob 5)).Nonempty :=
    (mem_closure_iff_nhds.mp fiveContact_mem_closure univ Filter.univ_mem).mono inter_subset_right
  have ho : IsOpen (connectedComponentIn U fiveContact) :=
    (overlap_open (isometry_of_strictDomain hn).continuous S).connectedComponentIn
  have hm := mem_connectedComponentIn hx
  obtain ⟨x, hx', h⟩ := mem_closure_iff_nhds.mp fiveContact_mem_closure _ (ho.mem_nhds hm)
  have hj := ho.isConnected_iff_isPathConnected.mp
    ⟨⟨x, hx'⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨γ, hγ⟩ := hj.joinedIn x hx' fiveContact hm
  let hg := (Hull.strict h).analyticAt
  let s := Element.entirePath hg γ.toContinuousMap
  have hi : Inside S s := fun t ↦ connectedComponentIn_subset _ fiveContact (hγ t)
  have h₀ : γ 0 ∈ strictDomain 5 S (a.glob 5) := γ.source.symm ▸ h
  refine ⟨s, hi, (Element.strict_of_iff hg).mpr h₀, γ.target, ?_,
    fun t ↦ ⟨((Hull.strict h₀).continue_path s hi rfl t).2, rfl⟩⟩
  intro he
  have h₁ : γ 1 ∈ strictDomain 5 S (a.glob 5) := (Element.strict_of_iff hg).mp he
  rw [γ.target] at h₁
  exact five_exit_radius.2.2.not_lt
    ((radius_lt_iff (by linarith [two_lt_necklaceRadius_five] : 0 < S)).mpr h₁)

end

end TDCSG.Continuation
