/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.AnalyticHull
public import TDCSG.Continuation.AnalyticPeriods
public import TDCSG.Supercritical.Necklace

/-!
# Translation identities in the analytic hull

One seed in an overlap propagates the translation along the entire convex overlap.
The lower necklace corner supplies the initial translation. Conjugation and a
three-point test for addition give the period rules.
-/

@[expose] public section

open Metric Set TDCSG.Supercritical TDCSG.Supercritical.Necklace
open scoped Real

namespace TDCSG.Continuation

variable {n : ℕ} {r : ℝ} {x s : ℂ}

local notation "L" => leftCenter
local notation "A" => Letter.glob n Letter.a
local notation "B" => Letter.glob n Letter.b
local notation "w" => Letter.factor n Letter.a

/-- The translation belongs to the hull everywhere that both endpoints lie
in the open left disk. -/
def HullPeriod (n : ℕ) (r : ℝ) (s : ℂ) : Prop :=
  ∀ x ∈ ball L r, x + s ∈ ball L r → Hull n r (fun z ↦ z + s) x

theorem Hull.period (h : Hull n r (fun z ↦ z + s) x)
    (hx : x ∈ ball L r) (hx' : x + s ∈ ball L r) : HullPeriod n r s := by
  have he (z : ℂ) : z ∈ ball (L - s) r ↔ z + s ∈ ball L r := by
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, show z - (L - s) = z + s - L by ring]
  intro y hy hy'
  refine h.extend (isOpen_ball.inter isOpen_ball)
    ((convex_ball L r).inter (convex_ball (L - s) r)).isPreconnected ?_
    ⟨hx, (he x).mpr hx'⟩ ⟨hy, (he y).mpr hy'⟩
  exact fun z hz ↦ ⟨.inl hz.1, .inl ((he z).mp hz.2)⟩

theorem Hull.letter (n : ℕ) (l : Letter) (hx : x ∈ ball l.center r) :
    Hull n r (l.glob n) x := by
  have hh : x ∈ closedBall l.center (dist x l.center) := mem_closedBall.mpr le_rfl
  exact .strict ⟨_, mem_ball.mp hx, [l], rfl, hh, hh, trivial⟩

theorem necklace_lower (hn : 5 ≤ n) :
    dist (-necklacePoint n) L = (Real.cos (π / n))⁻¹ ∧
    dist (-necklacePoint n) rightCenter = (Real.cos (π / n))⁻¹ ∧
    B (-necklacePoint n) = necklacePoint n ∧ A (necklacePoint n) = -necklacePoint n := by
  have ha : A (necklacePoint n) = -necklacePoint n := necklacePoint_first hn
  have hq : necklacePoint n ∈ necklaceLeft n := ⟨⟨0, by omega⟩, rfl⟩
  have hb : B (-necklacePoint n) = -A (necklacePoint n) := by
    simp only [Letter.glob, Letter.center, Letter.factor, leftCenter, rightCenter]
    ring
  refine ⟨necklaceLeft_dist hn (necklacePoint_neg_mem_left hn), ?_, by rw [hb, ha, neg_neg], ha⟩
  rw [rightCenter, ← neg_neg (1 : ℂ), dist_neg_neg]
  exact necklaceLeft_dist hn hq

private theorem left_step (z : ℂ) :
    Letter.glob n .a (z + 2 * ((Letter.factor n .a)⁻¹ - 1)) = Letter.glob n .b z := by
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  change L + w * (z + 2 * (w⁻¹ - 1) - L) = rightCenter + w * (z - rightCenter)
  rw [leftCenter, rightCenter]
  field_simp
  ring

private theorem left_rot (z t : ℂ) :
    Letter.glob n .a (z + (Letter.factor n .a)⁻¹ * t) = Letter.glob n .a z + t := by
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  change L + w * (z + w⁻¹ * t - L) = L + w * (z - L) + t
  field_simp
  ring

private theorem left_cancel (n : ℕ) (z : ℂ) : Letter.glob n .aInv (Letter.glob n .a z) = z :=
  (disks n).undo .a z

theorem hull_periods (hn : 5 ≤ n) (hr : (Real.cos (π / n))⁻¹ < r) :
    Periods n r (HullPeriod n r) := by
  have hA (z : ℂ) (hz : z ∈ ball L r) : A z ∈ ball L r :=
    mem_ball.mpr ((Letter.dist_glob n .a z).trans_lt (mem_ball.mp hz))
  constructor
  · let p := -necklacePoint n
    obtain ⟨h₁, h₂, h₃, h₄⟩ := necklace_lower hn
    have hp : p ∈ ball L r := mem_ball.mpr (h₁.trans_lt hr)
    have hq : B p ∈ ball L r := by
      rw [mem_ball, show B p = _ from h₃]
      change dist _ Letter.a.center < r
      rw [← Letter.dist_glob n .a, h₄]
      exact mem_ball.mp hp
    have hv := (Hull.letter n .b (x := p) (mem_ball.mpr (h₂.trans_lt hr))).trans
      (Hull.letter n .aInv hq)
    have he : Letter.glob n .aInv ∘ B = fun z ↦ z + 2 * (w⁻¹ - 1) := by
      funext z
      rw [Function.comp_apply, ← left_step, left_cancel]
    rw [he] at hv
    apply hv.period hp
    change dist _ Letter.a.center < r
    rw [← Letter.dist_glob n .a, left_step]
    exact mem_ball.mp hq
  · intro t ht z hz hz'
    have ha := hA z hz
    have hb := hA _ hz'
    rw [left_rot] at hb
    have hv := ((Hull.letter n .a hz).trans (ht _ ha hb)).trans (Hull.letter n .aInv hb)
    have he : Letter.glob n .aInv ∘ (fun y ↦ y + t) ∘ A = fun y ↦ y + w⁻¹ * t := by
      funext y
      simp only [Function.comp_apply]
      rw [← left_rot, left_cancel]
    rwa [he] at hv
  · intro t ht z hz hz'
    have he : z + -t + t = z := by ring
    have hv := (ht _ hz' (he.symm ▸ hz : z + -t + t ∈ ball L r)).inv (f := fun y ↦ y + -t)
      (fun y ↦ by simp) (fun y ↦ by simp)
    simpa using hv
  · intro z u v hz hu hv h₁ h₂
    have hh := (h₁ _ hz hu).trans (h₂ _ hu hv)
    have he : (fun y ↦ y + v) ∘ (fun y ↦ y + u) = fun y ↦ y + (u + v) :=
      funext fun _ ↦ add_assoc _ _ _
    rw [he] at hh
    exact hh.period hz (by rwa [← add_assoc])

end TDCSG.Continuation
