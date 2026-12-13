/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.DeepCoverSharp
import all TDCSG.Walls.DeepCoverContact
public import TDCSG.Walls.DeepRing
public import TDCSG.Supercritical.Basic

/-!
# Addressed translations into the two disks

The address is a middle-level label. Retaining it gives exact inversion.
-/

@[expose] public section

open Metric TDCSG.Supercritical

namespace TDCSG.Five.Label

/-- Translate a bulk centre to the disk centre of its layer. -/
noncomputable def foldChart (a : Label) (x : ℂ) : ℂ :=
  x - 2 * proj a + (2 * (weight a : ℂ) - 5)

/-- Recover the bulk point using the chart address. -/
noncomputable def unfoldChart (a : Label) (y : ℂ) : ℂ :=
  y - (2 * (weight a : ℂ) - 5) + 2 * proj a

/-- The address belongs to the given tiling and covers the point. -/
def FoldValid (k : ℕ) (r : ℝ) (a : Label) (x : ℂ) : Prop :=
  Deep a ∧ proj a ∈ penroseSide k ∧ ‖x - 2 * proj a‖ ≤ r

@[simp] theorem unfoldChart_foldChart (a : Label) (x : ℂ) :
    unfoldChart a (foldChart a x) = x := by simp [unfoldChart, foldChart]

@[simp] theorem foldChart_unfoldChart (a : Label) (x : ℂ) :
    foldChart a (unfoldChart a x) = x := by simp [unfoldChart, foldChart]

theorem foldValid_iff (k : ℕ) (r : ℝ) :
    (∀ x, ∃ a, FoldValid k r a x) ↔ 2 ≤ r := by
  constructor
  · intro h
    obtain ⟨a, ha, hp, hr⟩ := h (2 * proj shallowCenter)
    rw [← mul_sub, norm_mul, Complex.norm_two, norm_sub_rev] at hr
    linarith [shallow_distance k ⟨hp, a, ha, rfl⟩]
  · intro hr x
    obtain ⟨_, ⟨hp, a, ha, rfl⟩, hx⟩ := deep_cover_two k x
    exact ⟨a, ha, hp, hx.trans hr⟩

theorem FoldValid.mem_closedUnion {k : ℕ} {r : ℝ} {a : Label} {x : ℂ}
    (h : FoldValid k r a x) : foldChart a x ∈ closedUnion r := by
  rcases h.1 with ha | ha
  · left
    rw [leftDisk, mem_closedBall, dist_eq_norm, leftCenter, foldChart, ha]
    convert h.2.2 using 2
    push_cast
    ring
  · right
    rw [rightDisk, mem_closedBall, dist_eq_norm, rightCenter, foldChart, ha]
    convert h.2.2 using 2
    push_cast
    ring

/-- Already two addresses suffice to exhaust the disk union. -/
theorem foldChart_image (k : ℕ) (r : ℝ) (y : ℂ) :
    (∃ a x, FoldValid k r a x ∧ foldChart a x = y) ↔ y ∈ closedUnion r := by
  constructor
  · rintro ⟨a, x, hx, rfl⟩
    exact hx.mem_closedUnion
  rintro (h | h)
  · let a := deepRingCenter
    have ha : weight a = 2 := by decide
    refine ⟨a, unfoldChart a y, ⟨.inl ha, deepRing_penroseSide k (by decide), ?_⟩,
      foldChart_unfoldChart a y⟩
    rw [leftDisk, mem_closedBall, dist_eq_norm, leftCenter] at h
    rw [unfoldChart, add_sub_cancel_right, ha]
    convert h using 2
    push_cast
    ring
  · let a := deepRingCenter + basis 0
    have ha : weight a = 3 := by decide
    refine ⟨a, unfoldChart a y, ⟨.inr ha, deepRing_penroseSide k (by decide), ?_⟩,
      foldChart_unfoldChart a y⟩
    rw [rightDisk, mem_closedBall, dist_eq_norm, rightCenter] at h
    rw [unfoldChart, add_sub_cancel_right, ha]
    convert h using 2
    push_cast
    ring

/-- Two successive layers along the real direction have identical affine charts. -/
theorem foldChart_add_basis_zero (a : Label) : foldChart (a + basis 0) = foldChart a := by
  funext x
  simp [foldChart, dir]
  ring

end TDCSG.Five.Label

end
