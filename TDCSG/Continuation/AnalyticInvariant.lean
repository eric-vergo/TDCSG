/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.Germ

/-!
# Continuing an analytic symmetry across an overlap

Generator invariance gives an identity near every strict seed. Analyticity propagates
this identity across each preconnected overlap containing such a seed. No conclusion
about the existence of legal paths at the other points follows from this extension.
-/

@[expose] public section

open Filter Metric Set Topology
open TDCSG.CriticalRadius

namespace TDCSG.Continuation

variable {n : ℕ} {r s : ℝ} {x y : ℂ} {f : ℂ → ℂ} {U D : Set ℂ}

/-- Invariance under the generating rotations on their open disks. -/
def Invariant {E : Type*} (n : ℕ) (r : ℝ) (f : ℂ → E) : Prop :=
  ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ), ∀ z ∈ ball c r, f (rotation n c z) = f z

theorem Invariant.frame {E : Type*} {f : ℂ → E} {a : ℂ × ℂ} (hf : Invariant n r f) (hs : s < r)
    (ha : ReachableFrame n s x a) : (fun z ↦ f (a.1 * z + a.2)) =ᶠ[𝓝 x] f := by
  induction ha with
  | one => simp
  | @step u b c _ hc hm ih =>
    have h : Tendsto (fun z ↦ u * z + b) (𝓝 x) (𝓝 (u * x + b)) :=
      (continuousAt_const.mul continuousAt_id).add continuousAt_const
    have hm' : u * x + b ∈ ball c r := mem_ball.mpr ((mem_closedBall.mp hm).trans_lt hs)
    filter_upwards [ih, h.eventually (isOpen_ball.eventually_mem hm')] with z hz hz'
    refine Eq.trans (congrArg f ?_) ((hf c hc _ hz').trans hz)
    change Letter.factor n .a * u * z + (c + Letter.factor n .a * (b - c)) =
      c + Letter.factor n .a * (u * z + b - c)
    ring

theorem Invariant.eventuallyEq {E : Type*} {f : ℂ → E} (hf : Invariant n r f) (a : Motion n r x y) :
    f ∘ a.act =ᶠ[𝓝 x] f := by
  obtain ⟨s, hs, ha⟩ := a.legal
  refine EventuallyEq.trans (Eventually.of_forall fun z ↦ ?_) (hf.frame hs ha)
  exact congrArg f (show a.act z = a.slope * z + (y - a.slope * x) by unfold Motion.act; ring)

theorem Invariant.transport (hf : Invariant n r f) (a : Motion n r x y) (hn : n ≠ 0)
    (hx : AnalyticAt ℂ f x) (hy : AnalyticAt ℂ f y) :
    a.transport (.of hx) = .of hy := by
  rw [Motion.transport_of, HolGerm.of_eq_iff]
  exact hf.eventuallyEq (a.symm hn)

/-- Continue the identity along the overlap of a domain with its affine preimage. -/
theorem invariant_eqOn (hf : Invariant n r f) (a : Motion n r x y) (hD : AnalyticOnNhd ℂ f D)
    (hU : IsPreconnected U) (hx : x ∈ U) (hs : U ⊆ D ∩ a.act ⁻¹' D) :
    EqOn (f ∘ a.act) f U := by
  have h₁ : AnalyticOnNhd ℂ (f ∘ a.act) U :=
    fun z hz ↦ (hD _ (hs hz).2).comp (a.analyticAt z)
  exact h₁.eqOn_of_preconnected_of_eventuallyEq (fun _ hz ↦ hD _ (hs hz).1)
    hU hx (hf.eventuallyEq a)

end TDCSG.Continuation
