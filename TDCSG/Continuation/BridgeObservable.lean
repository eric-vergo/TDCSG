/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.BridgeCyclic

/-!
# Observables on inverse branches

For a holomorphic function on a disk, its continuation along a moving inverse
branch returns over every loop in that disk exactly when its initial germ is
invariant under the generator. Equality is tested upstairs before composition
with the initial branch.
-/

@[expose] public section

open Filter Set Topology Metric

namespace TDCSG.Continuation

noncomputable section

namespace Element

variable {q f g : ℂ → ℂ} {e : Element} {x : ℂ}

/-- Postcompose with a function defined analytically near the current value. -/
def observe (e : Element) (hf : AnalyticAt ℂ f e.value) : Element :=
  ⟨e.base, Germ.map f e.germ.val, by
    rcases e with ⟨z, p⟩
    obtain ⟨u, hu, rfl⟩ := p.exists_rep
    change AnalyticAt ℂ f (u z) at hf
    exact ⟨f ∘ u, hf.comp hu, rfl⟩⟩

theorem continuous_observe (s : C(unitInterval, Element))
    (hf : ∀ t, AnalyticAt ℂ f (s t).value) :
    Continuous (fun t ↦ observe (s t) (hf t)) := by
  rw [continuous_def]
  intro U hu
  have ho : IsOpen {e : Element | ∃ h : AnalyticAt ℂ f e.value, observe e h ∈ U} := by
    rintro u x hx ⟨h, h'⟩
    have ha : AnalyticAt ℂ f (u x) := h
    filter_upwards [hx.continuousAt.eventually ha.eventually_analyticAt,
      hu (f ∘ u) x (ha.comp hx) h'] with y hy hy' hy''
    exact ⟨hy, hy' (hy.comp hy'')⟩
  convert ho.preimage s.continuous using 1
  ext t
  exact ⟨fun h ↦ ⟨hf t, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- Analytic continuation of the observed branch is forced by the lifted path. -/
theorem observe_unique (s t : C(unitInterval, Element))
    (hf : ∀ u, AnalyticAt ℂ f (s u).value) (hb : base ∘ t = base ∘ s)
    (h : t 0 = observe (s 0) (hf 0)) : ∀ u, t u = observe (s u) (hf u) :=
  congrFun (lift_unique t.continuous (continuous_observe s hf) hb (a := 0) h)

/-- Composition with an inverse branch reflects equality of germs. -/
theorem Inverts.observe_eq_iff {hq : ∀ z, AnalyticAt ℂ q z} (he : Inverts hq e)
    (hf : AnalyticAt ℂ f e.value) (hg : AnalyticAt ℂ g e.value) :
    observe e hf = observe e hg ↔ f =ᶠ[𝓝 e.value] g := by
  suffices ∀ x (hx : deriv q x ≠ 0) (d : Element), d = branch hq hx →
      ∀ (h₁ : AnalyticAt ℂ f d.value) (h₂ : AnalyticAt ℂ g d.value),
        observe d h₁ = observe d h₂ ↔ f =ᶠ[𝓝 d.value] g from
    this _ he.regular e (he.eq_branch he.regular rfl) hf hg
  rintro x hx _ rfl h₁ h₂
  let u := (hq x).hasStrictDerivAt.localInverse _ _ _ hx
  have hu : AnalyticAt ℂ u (q x) := (hq x).analyticAt_localInverse hx
  change AnalyticAt ℂ f (u (q x)) at h₁
  change AnalyticAt ℂ g (u (q x)) at h₂
  change of (h₁.comp hu) = of (h₂.comp hu) ↔ _
  rw [of_eq_iff, value_branch]
  have hl : ∀ᶠ y in 𝓝 x, u (q y) = y := (hq x).hasStrictDerivAt.eventually_left_inverse hx
  constructor
  · intro h
    filter_upwards [(hq x).continuousAt.eventually h, hl] with y hy hy'
    simpa only [Function.comp_apply, hy'] using hy
  · intro h
    have ht : Tendsto u (𝓝 (q x)) (𝓝 x) := by
      simpa only [hl.self_of_nhds] using hu.continuousAt.tendsto
    exact h.comp_tendsto ht

theorem Inverts.observe_turn_iff {hq : ∀ z, AnalyticAt ℂ q z} (he : Inverts hq e)
    (hg : ∀ z, AnalyticAt ℂ g z) (hf : AnalyticAt ℂ f e.value)
    (ht : AnalyticAt ℂ f (post hg e).value) :
    observe (post hg e) ht = observe e hf ↔ f ∘ g =ᶠ[𝓝 e.value] f := by
  have h : AnalyticAt ℂ f (g e.value) := by rwa [value_post] at ht
  have heq : observe (post hg e) ht = observe e (h.comp (hg _)) := by
    rcases e with ⟨z, p⟩
    obtain ⟨u, hu, rfl⟩ := p.exists_rep
    rfl
  rw [heq, he.observe_eq_iff]

end Element

namespace Cyclic

open Element

variable {n : ℕ} {c : ℂ} {r : ℝ} {f : ℂ → ℂ} {e : Element}

/-- Returns of the observation are tested on every inverse path above a loop,
with values remaining in the disk of analyticity. -/
def Returns (c : ℂ) (r : ℝ) (e : Element) (hf : AnalyticOnNhd ℂ f (ball c r))
    (hx : e.value ∈ ball c r) : Prop :=
  ∀ s : C(unitInterval, Element), s 0 = e → (s 1).base = e.base →
    ∀ h : ∀ t, (s t).value ∈ ball c r, observe (s 1) (hf _ (h 1)) = observe e (hf _ hx)

/-- All loop tests reduce to a single local functional equation upstairs. -/
theorem returns_iff (hn : n ≠ 0) (he : Inverts (analytic_coord n c) e)
    (hc : e.value ≠ c) (hf : AnalyticOnNhd ℂ f (ball c r)) (hx : e.value ∈ ball c r) :
    Returns c r e hf hx ↔ f ∘ turn n c 1 =ᶠ[𝓝 e.value] f := by
  constructor
  · intro h
    obtain ⟨s, h₀, hb, ht, ha⟩ := realize hn he hc 1
    have hs := h s h₀ hb (fun t ↦ by
      rw [(ha t).2, mem_ball, arc_dist]
      exact mem_ball.mp hx)
    have hh : ∃ ha : AnalyticAt ℂ f (s 1).value, observe (s 1) ha = observe e (hf _ hx) :=
      ⟨_, hs⟩
    rw [ht] at hh
    obtain ⟨_, hs⟩ := hh
    exact (he.observe_turn_iff _ _ _).mp hs
  · intro h s h₀ hb hs
    have hi : Inverts (analytic_coord n c) (s 0) := h₀.symm ▸ he
    obtain ⟨k, hk, -⟩ := branches hn he (hi.along s 1) hc hb
    have ha : AnalyticOnNhd ℂ (f ∘ turn n c 1) (ball c r) := by
      intro z hz
      refine (hf _ ?_).comp (analytic_turn _ _ _ _)
      simpa [turn, mem_ball, dist_eq_norm, Letter.norm_factor] using hz
    have hall := ha.eqOn_of_preconnected_of_eventuallyEq hf
      (convex_ball c r).isPreconnected hx h
    have hp (m : ℕ) : EqOn (f ∘ turn n c m) f (ball c r) := by
      intro z hz
      change f (turn n c m z) = f z
      induction m with
      | zero => simp [turn]
      | succ m ih =>
        have hm : turn n c m z ∈ ball c r := by
          simpa [turn, mem_ball, dist_eq_norm, norm_pow, Letter.norm_factor] using hz
        have hm' : turn n c (m + 1) z = turn n c 1 (turn n c m z) := by
          simp [turn, pow_succ', mul_assoc]
        rw [hm']
        exact (hall hm).trans ih
    generalize_proofs h₁
    revert h₁
    rw [hk]
    intro h₁
    exact (he.observe_turn_iff _ _ _).mpr ((hp k).eventuallyEq_of_mem (isOpen_ball.mem_nhds hx))

end Cyclic

end

end TDCSG.Continuation
