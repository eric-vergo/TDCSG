/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.GermTaylor
public import TDCSG.Supercritical.Necklace
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Fivefold holonomy

Read words from left to right. At the inner radius the closed word `[a,b]` returns the
upper corner to itself. Above this radius it defines a strict loop with a primitive
fifth root as derivative. Its invariant Taylor series are precisely the series in
the fifth power of the local coordinate.
-/

@[expose] public section

open Complex Filter Metric Set Topology TDCSG.Supercritical TDCSG.Supercritical.Necklace
open scoped Real

namespace TDCSG.Continuation

noncomputable section

variable {r : ℝ} {x : ℂ}

local notation "q₅" => necklacePoint 5

theorem five_corner_left : Letter.glob 5 .a q₅ = -q₅ := necklacePoint_first le_rfl

theorem five_corner_right : Letter.glob 5 .b (-q₅) = q₅ := by
  have he : Letter.glob 5 .b (-q₅) = -Letter.glob 5 .a q₅ := by
    simp only [Letter.glob, Letter.factor, Letter.center, leftCenter, rightCenter]
    ring
  rw [he, five_corner_left, neg_neg]

theorem five_corner_dist : dist q₅ leftCenter = √5 - 1 := by
  rw [← necklace_inner_five]
  exact necklaceLeft_dist le_rfl ⟨⟨0, by decide⟩, rfl⟩

theorem five_corner_dist_right : dist (-q₅) rightCenter = √5 - 1 := by
  rw [rightCenter, ← neg_neg (1 : ℂ), dist_neg_neg]
  exact five_corner_dist

theorem five_wordValid_iff : WordValid 5 r [.a, .b] q₅ q₅ ↔ √5 - 1 ≤ r := by
  simp only [WordValid, five_corner_left, Letter.center, mem_closedBall, five_corner_dist,
    five_corner_dist_right, and_true, and_self]

theorem five_strict_word_iff : (∃ s < r, WordValid 5 s [.a, .b] q₅ q₅) ↔ √5 - 1 < r := by
  simp only [five_wordValid_iff]
  exact ⟨fun ⟨_, hs, hh⟩ ↦ hh.trans_lt hs, fun h ↦ ⟨_, h, le_rfl⟩⟩

/-- The strict loop whose first step is the left rotation and second the right rotation. -/
def fiveLoop (hr : √5 - 1 < r) : Motion 5 r q₅ q₅ where
  slope := Letter.factor 5 .a ^ 2
  legal := by
    let u := Letter.factor 5 .a
    have ha : leftCenter + u * (q₅ - leftCenter) = -q₅ := five_corner_left
    have hb : rightCenter + u * (-q₅ - rightCenter) = q₅ := five_corner_right
    have h : CriticalRadius.ReachableFrame 5 (√5 - 1) q₅ (1, 0) := .one
    have h₁ := h.step (c := leftCenter) (by simp) (by simp [mem_closedBall, five_corner_dist])
    have he : u * 1 * q₅ + (leftCenter + u * (0 - leftCenter)) = -q₅ := by
      linear_combination ha
    have h₂ := h₁.step (c := rightCenter) (by simp) (by
      rw [he, mem_closedBall, five_corner_dist_right])
    refine ⟨_, hr, ?_⟩
    convert h₂ using 1
    apply Prod.ext
    · simp [pow_two]
    · change q₅ - u ^ 2 * q₅ = rightCenter + u * (leftCenter + u * (0 - leftCenter) - rightCenter)
      linear_combination -u * ha - hb

theorem fiveLoop_act (hr : √5 - 1 < r) :
    (fiveLoop hr).act = globalWord 5 [.a, .b] := by
  funext z
  have h : globalWord 5 [.a, .b] q₅ = q₅ := by
    simp only [globalWord, five_corner_left, five_corner_right]
  simp only [Motion.act, fiveLoop, globalWord, Letter.glob, Letter.factor, Letter.center] at *
  linear_combination -h

theorem fiveLoop_primitive (hr : √5 - 1 < r) : IsPrimitiveRoot (fiveLoop hr).slope 5 := by
  have h : IsPrimitiveRoot (Letter.factor 5 .a) 5 := by
    rw [Letter.factor, exp_neg]
    exact (Complex.isPrimitiveRoot_exp 5 (by decide)).inv
  exact h.pow_of_coprime 2 (by decide)

theorem fiveLoop_derivative (hr : √5 - 1 < r) :
    IsPrimitiveRoot (deriv (globalWord 5 [.a, .b]) q₅) 5 := by
  rw [← fiveLoop_act hr]
  have hd : HasDerivAt (fiveLoop hr).act (fiveLoop hr).slope q₅ := by
    simpa only [mul_one] using!
      (((hasDerivAt_id' q₅).sub_const q₅).const_mul (fiveLoop hr).slope).const_add q₅
  rw [hd.deriv]
  exact fiveLoop_primitive hr

theorem five_pathIndependent_iff (hr : √5 - 1 < r) (p : HolGerm q₅) :
    PathIndependent 5 r p ↔ ∀ k, p.coeff k ≠ 0 → 5 ∣ k :=
  pathIndependent_iff_of_primitive (by decide) _ (fiveLoop_primitive hr) p

/-- A nonconstant invariant germ on the entire strict orbit, represented by a polynomial. -/
theorem fifth_power_example (r : ℝ) (x : ℂ) :
    ∃ hf : AnalyticAt ℂ (fun z ↦ (z - x) ^ 5) x,
      PathIndependent 5 r (.of hf) ∧ ¬(HolGerm.of hf).val.IsConstant := by
  have h : AnalyticOnNhd ℂ (fun z ↦ (z - x) ^ 5) univ :=
    fun _ _ ↦ (analyticAt_id.sub analyticAt_const).pow 5
  refine ⟨h x (mem_univ _), (pathIndependent_iff (by decide) _).mpr ?_, ?_⟩
  · intro a
    rw [Motion.transport_of, HolGerm.of_eq_iff]
    exact Eventually.of_forall fun z ↦ by
      simp [Motion.back, mul_pow, inv_pow, a.slope_pow (by decide)]
  · rintro ⟨c, hc⟩
    have he := h.eq_of_eventuallyEq (g := fun _ ↦ c) (fun _ _ ↦ analyticAt_const)
      (z₀ := x) hc
    have h₀ := congrFun he x
    have h₁ := congrFun he (x + 1)
    simp at h₀ h₁
    exact zero_ne_one (h₀.trans h₁.symm)

/-- The entire coordinate function has unique analytic extension, yet its germ changes
under affine transport around the two-step loop. -/
theorem five_coordinate_moves (hr : √5 - 1 < r) :
    ∃ hf : AnalyticAt ℂ (fun z ↦ z - q₅) q₅, (fiveLoop hr).transport (.of hf) ≠ .of hf := by
  have h : AnalyticOnNhd ℂ (fun z ↦ z - q₅) univ :=
    fun _ _ ↦ analyticAt_id.sub analyticAt_const
  refine ⟨h q₅ (mem_univ _), ?_⟩
  rw [Motion.transport_of, ne_eq, HolGerm.of_eq_iff]
  intro he
  have hg : AnalyticOnNhd ℂ ((fun z ↦ z - q₅) ∘ (fiveLoop hr).back) univ :=
    fun z _ ↦ (h _ (mem_univ _)).comp ((Motion.symm (fiveLoop hr) (by decide)).analyticAt z)
  have h₁ := congrFun (hg.eq_of_eventuallyEq h he) (q₅ + 1)
  exact (fiveLoop_primitive hr).ne_one (by decide) (by simpa [Motion.back] using h₁)

end

end TDCSG.Continuation
