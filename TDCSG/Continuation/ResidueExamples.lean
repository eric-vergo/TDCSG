/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ResidueHolonomy
import TDCSG.Continuation.BridgeCyclic
import TDCSG.CriticalRadius.QuarticCosets

/-!
# Two tests for algebraic continuation

The reciprocal cannot pass through zero. A square root returns to the
same point on the other branch and satisfies the single-point jet tests.
-/

@[expose] public section

open Filter Metric Set Topology TDCSG.Continuation.Element

namespace TDCSG.Continuation.AnalyticPath

noncomputable section

variable {x y : ℂ}

private theorem rep_at {e : Element} (h : e.base = x) :
    ∃ (f : ℂ → ℂ) (hf : AnalyticAt ℂ f x), e = of hf := by
  subst x
  exact e.exists_rep

/-- An interior visit to the pole rules out even an unspecified final germ. -/
theorem no_residueTransport_inv {γ : Path x y} (hx : x ≠ 0) (h : ∃ t, γ t = 0)
    (b : Germ (𝓝 y) ℂ) : ¬ ResidueTransport γ (fun z : ℂ ↦ z⁻¹) b := by
  rintro hr
  obtain ⟨t, ht⟩ := h
  obtain ⟨f, g, hf, _, he, _, s, hs⟩ := hr.lift
  obtain ⟨u, hu, hu'⟩ := rep_at ((hs t).trans ht)
  let δ : Path x 0 := ⟨⟨fun v ↦ γ (t * v), by fun_prop⟩, by simp, by simp [ht]⟩
  have hl : Lift δ (fun z : ℂ ↦ z⁻¹) u :=
    ⟨f, u, hf, hu, he, rfl, ⟨⟨fun v ↦ s (t * v), by fun_prop⟩, by simp, by simp [hu']⟩,
      fun _ ↦ hs _⟩
  have hm := (entire δ (f := id) (fun _ ↦ analyticAt_id)).mul hl
  have hi : ((id : ℂ → ℂ) : Germ (𝓝 x) ℂ) * (fun z : ℂ ↦ z⁻¹) = 1 := by
    rw [← Germ.coe_mul, ← Germ.coe_one]
    apply Germ.coe_eq.mpr
    filter_upwards [isOpen_ne.eventually_mem hx] with z hz using mul_inv_cancel₀ hz
  rw [hi, ← Germ.coe_mul] at hm
  have heq := Germ.coe_eq.mp (hm.unique (entire δ (f := fun _ ↦ 1) (fun _ ↦ analyticAt_const)))
  have hz : (0 : ℂ) * u 0 = 1 := heq.eq_of_nhds
  simp at hz

open TDCSG.Continuation.Cyclic TDCSG.CriticalRadius

/-- A loop based at one, avoiding zero, whose terminal germ is the negative of
the starting square root. Gluing every pair of spatially meeting disks would fail. -/
theorem squareRoot_jetTransport :
    ∃ (γ : Path (1 : ℂ) 1) (f : ℂ → ℂ), (∀ t, γ t ≠ 0) ∧ AnalyticAt ℂ f 1 ∧
      f 1 = 1 ∧ (∀ᶠ z in 𝓝 (1 : ℂ), f z ^ 2 = z) ∧ JetTransport γ f (-f) ∧
      ¬ ResidueTransport γ f f := by
  have hq := analytic_coord 2 0
  have hr := regular (n := 2) (by decide) (c := 0) (x := 1) one_ne_zero
  have hb : (branch hq hr).base = 1 := by
    change coord 2 0 1 = 1
    simp [coord]
  obtain ⟨f, hf, he⟩ := rep_at hb
  have hv : f 1 = 1 := (congrArg Element.value he.symm).trans (value_branch hq hr)
  have hi := inverts_branch hq hr
  rw [he] at hi
  obtain ⟨s, h₀, _, h₁, ha⟩ := realize (by decide) hi (show f 1 ≠ 0 by simp [hv]) 1
  have ht : turn 2 0 1 ∘ f = -f := by
    funext z
    simp [turn, (isPrimitiveRoot_factor (by decide : 2 ≠ 0)).eq_neg_one_of_two_right]
  have hs : s 1 = of hf.neg := by
    rw [h₁, post_of]
    exact of_eq_iff.mpr (EventuallyEq.of_eq ht)
  let γ : Path (1 : ℂ) 1 :=
    ⟨⟨fun t ↦ (s t).base, continuous_base.comp s.continuous⟩,
      congrArg Element.base h₀, congrArg Element.base hs⟩
  have hl : Lift γ f (-f) := ⟨f, -f, hf, hf.neg, rfl, rfl, ⟨s, h₀, hs⟩, fun _ ↦ rfl⟩
  refine ⟨γ, f, fun t ↦ (ha t).1, hf, hv, ?_, (lift_iff_jetTransport hf hf.neg).mp hl, ?_⟩
  · filter_upwards [(inverts_of_iff hq).mp hi] with z hz
    simpa [Function.comp_def, coord] using hz
  · intro h
    have heq := (Germ.coe_eq.mp (hl.unique h.lift)).eq_of_nhds
    norm_num [hv] at heq

end

end TDCSG.Continuation.AnalyticPath
