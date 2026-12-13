/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.GermMotion

/-!
# Holomorphic germs under strict motion

Transport is precomposition with the inverse affine map. It respects composition and
identity, and depends only on the endpoint exactly when the source loops fix the germ.
-/

@[expose] public section

open Filter Topology

namespace TDCSG.Continuation

noncomputable section

/-- A function germ with at least one analytic representative. -/
@[ext]
structure HolGerm (x : ℂ) where
  val : Germ (𝓝 x) ℂ
  analytic : ∃ f : ℂ → ℂ, AnalyticAt ℂ f x ∧ (f : Germ (𝓝 x) ℂ) = val

variable {n : ℕ} {r : ℝ} {x y z : ℂ} {f g : ℂ → ℂ}

/-- The germ of an analytic function. -/
def HolGerm.of (hf : AnalyticAt ℂ f x) : HolGerm x := ⟨f, f, hf, rfl⟩

theorem HolGerm.of_eq_iff {hf : AnalyticAt ℂ f x} {hg : AnalyticAt ℂ g x} :
    of hf = of hg ↔ f =ᶠ[𝓝 x] g :=
  ⟨fun h ↦ Germ.coe_eq.mp (congrArg val h), fun h ↦ HolGerm.ext h.germ_eq⟩

theorem HolGerm.exists_rep (p : HolGerm x) :
    ∃ (f : ℂ → ℂ) (hf : AnalyticAt ℂ f x), p = of hf := by
  obtain ⟨f, hf, he⟩ := p.analytic
  exact ⟨f, hf, HolGerm.ext he.symm⟩

namespace Motion

/-- The inverse affine change of coordinates. -/
def back (a : Motion n r x y) (t : ℂ) : ℂ := x + a.slope⁻¹ * (t - y)

@[simp] theorem back_tgt (a : Motion n r x y) : a.back y = x := by simp [back]

theorem back_analytic (a : Motion n r x y) (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (f ∘ a.back) y := by
  have ha : AnalyticAt ℂ a.back y :=
    analyticAt_const.add (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
  exact AnalyticAt.comp (by simpa using hf : AnalyticAt ℂ f (a.back y)) ha

theorem back_tendsto (a : Motion n r x y) : Tendsto a.back (𝓝 y) (𝓝 x) := by
  simpa using (a.back_analytic (f := id) analyticAt_id).continuousAt.tendsto

/-- Pull back a holomorphic germ by the inverse. The use of `Germ.compTendsto`
makes this independent of the analytic representative. -/
def transport (a : Motion n r x y) (p : HolGerm x) : HolGerm y where
  val := p.val.compTendsto a.back a.back_tendsto
  analytic := by
    obtain ⟨f, hf, rfl⟩ := p.exists_rep
    exact ⟨_, a.back_analytic hf, rfl⟩

@[simp] theorem transport_of (a : Motion n r x y) (hf : AnalyticAt ℂ f x) :
    a.transport (.of hf) = .of (a.back_analytic hf) := rfl

@[simp] theorem transport_refl (n : ℕ) (r : ℝ) (p : HolGerm x) :
    (refl n r x).transport p = p := by
  obtain ⟨f, hf, rfl⟩ := p.exists_rep
  rw [transport_of, HolGerm.of_eq_iff]
  exact Eventually.of_forall fun t ↦ by simp [back, refl]

theorem transport_trans (a : Motion n r x y) (b : Motion n r y z) (p : HolGerm x) :
    (a.trans b).transport p = b.transport (a.transport p) := by
  obtain ⟨f, hf, rfl⟩ := p.exists_rep
  rw [transport_of, transport_of, transport_of, HolGerm.of_eq_iff]
  refine Eventually.of_forall fun t ↦ congrArg f ?_
  simp only [back, trans, mul_inv_rev]
  ring

/-- Transport in both directions is inverse on the full space of holomorphic germs. -/
def transportEquiv (a : Motion n r x y) (hn : n ≠ 0) : HolGerm x ≃ HolGerm y where
  toFun := a.transport
  invFun := (a.symm hn).transport
  left_inv p := by rw [← transport_trans, trans_symm, transport_refl]
  right_inv p := by rw [← transport_trans, symm_trans, transport_refl]

end Motion

/-- Every pair of strict paths with a common endpoint gives the same germ there. -/
def PathIndependent (n : ℕ) (r : ℝ) (p : HolGerm x) : Prop :=
  ∀ (y : ℂ) (a b : Motion n r x y), a.transport p = b.transport p

theorem pathIndependent_iff (hn : n ≠ 0) (p : HolGerm x) :
    PathIndependent n r p ↔ ∀ a : Motion n r x x, a.transport p = p := by
  constructor
  · intro h a
    exact (h x a (.refl n r x)).trans (Motion.transport_refl n r p)
  · intro h y a b
    have he := congrArg b.transport (h (a.trans (b.symm hn)))
    rwa [← Motion.transport_trans, Motion.trans_assoc, Motion.symm_trans, Motion.trans_refl] at he

end

end TDCSG.Continuation
