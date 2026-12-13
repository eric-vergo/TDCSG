/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.AnalyticInvariant
public import TDCSG.Continuation.GermFullness
public import TDCSG.Continuation.GermRadius

/-!
# Analytic extension of motion domains

Start with strict paths and close under composition, inversion and extension
through connected open overlaps. The empty path is also allowed outside the open
union. Every label is still a global word. A real analytic invariant satisfies each
of the resulting identities as an equality of germs.
-/

@[expose] public section

open Filter Set Topology TDCSG.Supercritical

namespace TDCSG.Continuation

/-- The least family of motion domains admitting the analytic extension rule. -/
inductive Hull (n : ℕ) (r : ℝ) : (ℂ → ℂ) → ℂ → Prop where
  | strict {g x} (h : x ∈ strictDomain n r g) : Hull n r g x
  | trans {g f x} (h : Hull n r g x) (h' : Hull n r f (g x)) : Hull n r (f ∘ g) x
  | inv {g f x} (h : Hull n r g x) (hl : Function.LeftInverse f g)
      (hr : Function.RightInverse f g) : Hull n r f (g x)
  | extend {g x y U} (h : Hull n r g x) (ho : IsOpen U) (hc : IsPreconnected U)
      (hu : U ⊆ openUnion r ∩ g ⁻¹' openUnion r) (hx : x ∈ U) (hy : y ∈ U) : Hull n r g y

variable {n : ℕ} {r : ℝ} {g f : ℂ → ℂ} {x : ℂ}

theorem Hull.word (h : Hull n r g x) : ∃ w, globalWord n w = g := by
  induction h with
  | strict h =>
    obtain ⟨_, _, w, he, _⟩ := h
    exact ⟨w, he⟩
  | trans _ _ ih ih' =>
    obtain ⟨w, rfl⟩ := ih
    obtain ⟨v, rfl⟩ := ih'
    exact ⟨_, funext (Family.globalWord_append n w v)⟩
  | @inv g f _ _ _ hr ih =>
    obtain ⟨w, rfl⟩ := ih
    exact ⟨w.reverse.map Family.inverseLetter, funext fun z ↦ by
      rw [← hr z, Family.globalWord_reverse_inverse, hr]⟩
  | extend _ _ _ _ _ _ ih => exact ih

theorem Hull.analyticAt (h : Hull n r g x) (z : ℂ) : AnalyticAt ℂ g z := by
  obtain ⟨w, rfl⟩ := h.word
  clear h
  induction w generalizing z with
  | nil => exact analyticAt_id
  | cons l w ih =>
    have hl : AnalyticAt ℂ (l.glob n) z :=
      analyticAt_const.add (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
    exact (ih _).comp hl

theorem Full.strict_of_hull (hf : Full n r) (hr : 0 < r) (h : Hull n r g x) :
    x ∈ strictDomain n r g := by
  induction h with
  | strict h => exact h
  | trans _ _ ih ih' =>
    exact (radius_lt_iff hr).mp ((radius_comp_le _ _ _ _).trans_lt
      (max_lt ((radius_lt_iff hr).mpr ih) ((radius_lt_iff hr).mpr ih')))
  | inv _ hl hr' ih =>
    apply (radius_lt_iff hr).mp
    rw [radius_inv hl hr']
    exact (radius_lt_iff hr).mpr ih
  | extend _ _ hc hu hx hy ih => exact hf _ _ hu hc ⟨_, hx, ih⟩ hy

theorem Invariant.hull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : Invariant n r f) (hn : n ≠ 0)
    (ha : AnalyticOnNhd ℝ f (openUnion r)) (h : Hull n r g x) :
    f ∘ g =ᶠ[𝓝 x] f := by
  induction h with
  | strict h =>
    obtain ⟨a, he⟩ := (strict_active_iff_motion hn).mp h
    exact he ▸ hf.eventuallyEq a
  | trans h _ ih ih' =>
    exact (ih'.comp_tendsto (h.analyticAt _).continuousAt.tendsto).trans ih
  | @inv g v x h hl hr ih =>
    have ht : Tendsto v (𝓝 (g x)) (𝓝 x) := by
      simpa only [hl x] using ((h.inv hl hr).analyticAt (g x)).continuousAt.tendsto
    filter_upwards [ht.eventually ih] with z hz
    exact hz.symm.trans (congrArg f (hr z))
  | @extend g x y U h ho hc hu hx hy ih =>
    have h₁ : AnalyticOnNhd ℝ (f ∘ g) U :=
      fun z hz ↦ (ha _ (hu hz).2).comp (h.analyticAt z).restrictScalars
    have he := h₁.eqOn_of_preconnected_of_eventuallyEq (fun _ hz ↦ ha _ (hu hz).1) hc hx ih
    exact he.eventuallyEq_of_mem (ho.mem_nhds hy)

end TDCSG.Continuation
