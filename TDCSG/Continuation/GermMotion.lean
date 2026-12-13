/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Family.CollisionIsolation
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Order.Filter.Germ.Basic

/-!
# Strict affine motion arrows

The arrow from `x` to `y` with slope `u` acts by `z ↦ y + u * (z - x)`. It must be
realizable at a smaller closed radius, so a finite path has slack at every letter.
The endpoints and slope determine the whole motion, regardless of the realizing path.
-/

@[expose] public section

open Filter Metric Set Topology
open TDCSG.CriticalRadius

namespace TDCSG.Continuation

noncomputable section

/-- A strict affine motion between two specified points. -/
@[ext]
structure Motion (n : ℕ) (r : ℝ) (x y : ℂ) where
  slope : ℂ
  legal : ∃ s < r, ReachableFrame n s x (slope, y - slope * x)

namespace Motion

variable {n : ℕ} {r : ℝ} {x y z w : ℂ}

/-- Global affine representative of a local motion. -/
def act (a : Motion n r x y) (t : ℂ) : ℂ := y + a.slope * (t - x)

@[simp] theorem act_src (a : Motion n r x y) : a.act x = y := by simp [act]

theorem slope_pow (a : Motion n r x y) (hn : n ≠ 0) : a.slope ^ n = 1 := by
  obtain ⟨_, _, hf⟩ := a.legal
  exact hf.pow_fst_eq_one hn

theorem slope_ne_zero (a : Motion n r x y) (hn : n ≠ 0) : a.slope ≠ 0 := by
  intro h
  simpa [h, zero_pow hn] using a.slope_pow hn

/-- The empty path. -/
def refl (n : ℕ) (r : ℝ) (x : ℂ) : Motion n r x x :=
  ⟨1, r - 1, sub_lt_self _ one_pos, by simpa using
    (ReachableFrame.one (n := n) (r := r - 1) (p := x))⟩

/-- Follow the first motion by the second. -/
def trans (a : Motion n r x y) (b : Motion n r y z) : Motion n r x z where
  slope := b.slope * a.slope
  legal := by
    obtain ⟨s, hs, ha⟩ := a.legal
    obtain ⟨t, ht, hb⟩ := b.legal
    refine ⟨max s t, max_lt hs ht, ?_⟩
    have hc := (ha.mono (le_max_left s t)).comp (g := (b.slope, z - b.slope * y))
      (by simpa using hb.mono (le_max_right s t))
    convert hc using 1
    apply Prod.ext
    · rfl
    · dsimp
      ring

/-- Follow the reversed path from the endpoint. -/
def symm (a : Motion n r x y) (hn : n ≠ 0) : Motion n r y x where
  slope := a.slope⁻¹
  legal := by
    obtain ⟨s, hs, ha⟩ := a.legal
    refine ⟨s, hs, ?_⟩
    have h := Family.reachableFrame_inv hn ha
    have he : -(a.slope⁻¹ * (y - a.slope * x)) = x - a.slope⁻¹ * y := by
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ (a.slope_ne_zero hn)]
      ring
    simpa [he] using h

@[simp] theorem refl_trans (a : Motion n r x y) : (refl n r x).trans a = a :=
  Motion.ext (mul_one _)

@[simp] theorem trans_refl (a : Motion n r x y) : a.trans (refl n r y) = a :=
  Motion.ext (one_mul _)

theorem trans_assoc (a : Motion n r x y) (b : Motion n r y z) (c : Motion n r z w) :
    (a.trans b).trans c = a.trans (b.trans c) := Motion.ext (mul_assoc _ _ _).symm

@[simp] theorem trans_symm (a : Motion n r x y) (hn : n ≠ 0) :
    a.trans (a.symm hn) = refl n r x := Motion.ext (inv_mul_cancel₀ (a.slope_ne_zero hn))

@[simp] theorem symm_trans (a : Motion n r x y) (hn : n ≠ 0) :
    (a.symm hn).trans a = refl n r y := Motion.ext (mul_inv_cancel₀ (a.slope_ne_zero hn))

@[simp] theorem act_refl (n : ℕ) (r : ℝ) (x t : ℂ) : (refl n r x).act t = t := by
  simp [act, refl]

@[simp] theorem act_trans (a : Motion n r x y) (b : Motion n r y z) (t : ℂ) :
    (a.trans b).act t = b.act (a.act t) := by
  simp only [act, trans]
  ring

theorem analyticAt (a : Motion n r x y) (t : ℂ) : AnalyticAt ℂ a.act t :=
  analyticAt_const.add (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))

theorem tendsto (a : Motion n r x y) : Tendsto a.act (𝓝 x) (𝓝 y) := by
  simpa using (a.analyticAt x).continuousAt.tendsto

end Motion

end

end TDCSG.Continuation
