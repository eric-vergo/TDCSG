/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.AnalyticCover
import Mathlib.Analysis.Convex.Contractible

/-!
# Continuous sections are holomorphic functions

A section of the projection on an open set recovers a holomorphic function there
by evaluation. In particular, the full projection cannot be a covering of the plane:
a global section through the germ of the reciprocal at one would remove its pole.
-/

@[expose] public section

open Filter Set Topology

namespace TDCSG.Continuation.Element

noncomputable section

/-- Evaluate a germ at its base point. -/
def value (e : Element) : ℂ :=
  e.germ.val.liftOn (fun f ↦ f e.base) fun _ _ h ↦ h.eq_of_nhds

theorem exists_rep (e : Element) :
    ∃ (f : ℂ → ℂ) (hf : AnalyticAt ℂ f e.base), e = of hf := by
  rcases e with ⟨x, p⟩
  obtain ⟨f, hf, rfl⟩ := p.exists_rep
  exact ⟨f, hf, rfl⟩

private theorem of_congr {f : ℂ → ℂ} {x y : ℂ} (h : x = y) (hx : AnalyticAt ℂ f x)
    (hy : AnalyticAt ℂ f y) : of hx = of hy := by subst y; rfl

theorem section_analytic {D : Set ℂ} {s : ℂ → Element} (ho : IsOpen D)
    (hc : ContinuousOn s D) (hp : EqOn (base ∘ s) id D) :
    ∃ hf : AnalyticOnNhd ℂ (value ∘ s) D, ∀ z : D, sectionOf hf z = s z := by
  have h (x : ℂ) (hx : x ∈ D) :
      ∃ ht : AnalyticAt ℂ (value ∘ s) x, of ht = s x := by
    have he : (s x).base = x := hp hx
    obtain ⟨f, hf, hs⟩ := (s x).exists_rep
    have hmem : s x ∈ sheet f univ := by
      refine ⟨mem_univ _, hf, ?_⟩
      have ht : Element.mk (s x).base (s x).germ = Element.mk (s x).base (.of hf) := hs
      rw [Element.mk.injEq, heq_eq_eq] at ht
      exact ht.2
    have hg : f =ᶠ[𝓝 x] value ∘ s := by
      have ht := (hc.continuousAt (ho.mem_nhds hx)).eventually
        ((isOpen_sheet f isOpen_univ).eventually_mem hmem)
      filter_upwards [ht, ho.eventually_mem hx] with z hz hz'
      obtain ⟨hf', hh⟩ := hz.2
      have hvalue : value (s z) = f (s z).base := by
        unfold value
        rw [hh]
        rfl
      exact ((congrArg f (show (s z).base = z from hp hz')).symm.trans hvalue.symm)
    have hf' : AnalyticAt ℂ f x := he ▸ hf
    refine ⟨hf'.congr hg, ((of_eq_iff (hg := hf')).mpr hg.symm).trans ?_⟩
    exact (of_congr he.symm hf' hf).trans hs.symm
  choose ha he using h
  exact ⟨ha, fun z ↦ he z z.2⟩

theorem not_covering : ¬IsCoveringMap base := by
  intro hc
  let e := of (analyticAt_inv (𝕜 := ℂ) (one_ne_zero : (1 : ℂ) ≠ 0))
  obtain ⟨s, ⟨hs, he⟩, _⟩ := hc.existsUnique_continuousMap_lifts (ContinuousMap.id ℂ) 1 e rfl
  obtain ⟨ha, h⟩ := section_analytic isOpen_univ s.continuous.continuousOn
    (show EqOn (base ∘ s) id univ from fun x _ ↦ congrFun he x)
  have h₁ : value ∘ s =ᶠ[𝓝 (1 : ℂ)] Inv.inv :=
    (of_eq_iff (hf := ha _ (mem_univ 1)) (hg := analyticAt_inv one_ne_zero)).mp
      ((h ⟨1, mem_univ _⟩).trans hs)
  have hm : AnalyticOnNhd ℂ (fun z ↦ z * value (s z)) univ :=
    fun z hz ↦ analyticAt_id.mul (ha z hz)
  have hnear : (fun z ↦ z * value (s z)) =ᶠ[𝓝 (1 : ℂ)] (fun _ ↦ (1 : ℂ)) := by
    filter_upwards [h₁, isOpen_ne.eventually_mem (one_ne_zero : (1 : ℂ) ≠ 0)] with z hz hz'
    exact (congrArg (z * ·) hz).trans (mul_inv_cancel₀ hz')
  have hzero := congrFun (hm.eq_of_eventuallyEq (fun _ _ ↦ analyticAt_const) hnear) 0
  simp at hzero

end

end TDCSG.Continuation.Element
