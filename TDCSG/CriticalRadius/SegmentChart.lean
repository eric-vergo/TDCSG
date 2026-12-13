/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.FrameReturn

/-!
# Transverse height on an invariant open set

The frame factor and the reference height select a line through each piece of
the open set. The signed displacement from that line is preserved by all frames.
-/

@[expose] public section

open Set TDCSG.Family

namespace TDCSG.CriticalRadius

/-- Signed transverse displacement from the labelled line. -/
noncomputable def segmentHeight (f : ℂ → ℂ) (g : ℂ → ℝ) (V x : ℂ) : ℝ :=
  (x / (f x * V)).im - g x

/-- Locally constant frame and height labels on an open set where every frame
preserves the transverse displacement and transports the frame label. -/
structure IsSegmentChart (n : ℕ) (s : ℝ) (U : Set ℂ) (f : ℂ → ℂ) (g : ℂ → ℝ) (V : ℂ) : Prop where
  isOpen : IsOpen U
  finite : ((fun x ↦ (f x, g x)) '' U).Finite
  uniform : ∃ ε > 0, ∀ x ∈ U, ∀ y ∈ U, dist x y < ε → f x = f y ∧ g x = g y
  pow : ∀ x ∈ U, f x ^ n = 1
  norm : ‖V‖ = 1
  algebraic : IsAlgebraic ℚ V
  transport : ∀ y ∈ U, ∀ α z, z ∈ frameEndpoints n s y α →
    z ∈ U ∧ f z = α * f y ∧ segmentHeight f g V z = segmentHeight f g V y

variable {n : ℕ} {s t : ℝ} {U : Set ℂ} {f : ℂ → ℂ} {g : ℂ → ℝ} {V : ℂ}

/-- The same chart works at every smaller radius. -/
theorem IsSegmentChart.mono (h : IsSegmentChart n s U f g V) (ht : t ≤ s) :
    IsSegmentChart n t U f g V where
  __ := h
  transport := by
    rintro y hy α z ⟨w, hw, hz⟩
    exact h.transport y hy α z ⟨w, hw.mono ht, hz⟩

/-- Transport in terms of the two coefficients of a reachable affine map. -/
theorem IsSegmentChart.transport_frame (h : IsSegmentChart n s U f g V) (hn : n ≠ 0)
    (y : ℂ) (hy : y ∈ U) (a : ℂ × ℂ) (ha : ReachableFrame n s y a) :
    a.1 * y + a.2 ∈ U ∧ f (a.1 * y + a.2) = a.1 * f y ∧
      segmentHeight f g V (a.1 * y + a.2) = segmentHeight f g V y :=
  h.transport y hy _ _ ((mem_frameEndpoints_iff_reachableFrame hn).mpr
    (by rw [add_sub_cancel_left]; exact ha))

end TDCSG.CriticalRadius

end
