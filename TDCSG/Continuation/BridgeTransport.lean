/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.Bridge
import Mathlib.Analysis.Convex.PathConnected

/-!
# Affine transport of analytic paths

Changing the independent variable transports an entire path of germs. Applying an
entire observable instead changes the dependent variable. Only the former necessarily
preserves the marked value.
-/

@[expose] public section

open Filter Set Topology

namespace TDCSG.Continuation.Element

noncomputable section

variable {n : ℕ} {r : ℝ} {x y z : ℂ} {f g : ℂ → ℂ}

theorem continuous_value : Continuous value := by
  rw [continuous_def]
  intro U hu f x hf hx
  exact (hf.continuousAt.eventually (hu.eventually_mem (show f x ∈ U from hx))).mono
    fun _ hz _ ↦ hz

/-- Apply an entire observable to the values of each germ. -/
def post (hg : ∀ w, AnalyticAt ℂ g w) (e : Element) : Element :=
  ⟨e.base, Germ.map g e.germ.val, by
    obtain ⟨f, hf, he⟩ := e.germ.exists_rep
    rw [he]
    exact ⟨g ∘ f, (hg _).comp hf, rfl⟩⟩

theorem post_of (hg : ∀ w, AnalyticAt ℂ g w) (hf : AnalyticAt ℂ f z) :
    post hg (of hf) = of ((hg _).comp hf) := rfl

theorem value_post (hg : ∀ w, AnalyticAt ℂ g w) (e : Element) :
    (post hg e).value = g e.value := by
  rcases e with ⟨z, p⟩
  obtain ⟨f, hf, rfl⟩ := p.exists_rep
  rfl

theorem continuous_post (hg : ∀ w, AnalyticAt ℂ g w) : Continuous (post hg) := by
  rw [continuous_def]
  intro U hu f z hf hz
  exact (hu (g ∘ f) z ((hg _).comp hf) hz).mono fun _ hh hf' ↦ hh ((hg _).comp hf')

variable (a : Motion n r x y) (hn : n ≠ 0)

include hn in
theorem back_act (t : ℂ) : a.back (a.act t) = t := by
  simp [Motion.back, Motion.act, ← mul_assoc, inv_mul_cancel₀ (a.slope_ne_zero hn)]

include hn in
theorem back_at (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (f ∘ a.back) (a.act z) :=
  (show AnalyticAt ℂ f (a.back (a.act z)) by rw [back_act a hn]; exact hf).comp
    (a.symm hn |>.analyticAt _)

include hn in
theorem back_limit : Tendsto a.back (𝓝 (a.act z)) (𝓝 z) := by
  simpa only [show (a.symm hn).act = a.back from rfl, back_act a hn] using
    ((a.symm hn).analyticAt (a.act z)).continuousAt.tendsto

/-- Extend a motion's affine coordinate change to all elements. Legality is only
assumed at the original source. -/
def push (a : Motion n r x y) (hn : n ≠ 0) (e : Element) : Element :=
  ⟨a.act e.base, e.germ.val.compTendsto a.back (back_limit a hn), by
    obtain ⟨f, hf, he⟩ := e.germ.exists_rep
    rw [he]
    exact ⟨_, back_at a hn hf, rfl⟩⟩

theorem push_at_source (p : HolGerm x) :
    push a hn ⟨x, p⟩ = ⟨y, a.transport p⟩ := by
  obtain ⟨f, hf, rfl⟩ := p.exists_rep
  change of (back_at a hn hf) = of (a.back_analytic hf)
  generalize_proofs h
  revert h
  rw [a.act_src]
  intro
  rfl

theorem continuous_push : Continuous (push a hn) := by
  rw [continuous_def]
  intro U hu f z hf hz
  have h := (a.analyticAt z).continuousAt.eventually
    (hu (f ∘ a.back) _ (back_at a hn hf) hz)
  exact h.mono fun _ hh hf' ↦ hh (back_at a hn hf')

theorem value_push (e : Element) : (push a hn e).value = e.value := by
  rcases e with ⟨z, p⟩
  obtain ⟨f, hf, rfl⟩ := p.exists_rep
  exact congrArg f (back_act a hn z)

/-- An analytic continuation over the image path starting with the transported
germ is exactly the transport of the original continuation, branch by branch. -/
theorem push_unique (s t : C(unitInterval, Element))
    (hb : ∀ u, (t u).base = a.act (s u).base) (h₀ : t 0 = push a hn (s 0)) :
    ∀ u, t u = push a hn (s u) :=
  congrFun (lift_unique t.continuous ((continuous_push a hn).comp s.continuous)
    (funext hb) (a := 0) h₀)

/-- A change of branch value cannot be achieved by changing coordinates alone. -/
theorem obstruction (s : C(unitInterval, Element)) (h : (s 1).value ≠ (s 0).value) :
    ∀ b : Motion n r (s 0).base (s 1).base, s 1 ≠ push b hn (s 0) :=
  fun b he ↦ h ((congrArg value he).trans (value_push b hn _))

/-- Even when a strict motion connects two distinct points, the identity function
continues between them in a way no affine pullback realizes. -/
theorem identity_counterexample (h : x ≠ y) (ha : Nonempty (Motion n r x y)) :
    ∃ s : C(unitInterval, Element), (s 0).base = x ∧ (s 1).base = y ∧
      Nonempty (Motion n r (s 0).base (s 1).base) ∧
      ∀ b : Motion n r (s 0).base (s 1).base, s 1 ≠ push b hn (s 0) := by
  let γ := Path.segment x y
  let s := entirePath (g := id) (fun _ ↦ analyticAt_id) γ.toContinuousMap
  have h₀ : (s 0).base = x := γ.source
  have h₁ : (s 1).base = y := γ.target
  refine ⟨s, h₀, h₁, by rwa [h₀, h₁], obstruction hn s ?_⟩
  change γ 1 ≠ γ 0
  rwa [γ.target, γ.source, ne_comm]

end

end TDCSG.Continuation.Element
