/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Smoothing
import Mathlib.Tactic

/-!
# The first merger of drift classes under one deletion
-/

namespace DriftFirstMerge

open TDCSG.Smoothing.DriftBands
open TDCSG.Smoothing.DetunedLoss (row phases cover realize)
open TDCSG.Walls.DeletedPulse (dropTick tick)

private def compatible (p b₁ a₁ b₂ a₂ L : ℕ) : Prop :=
  ∀ u ∈ phases p b₁ a₁ L, ∀ d : Fin L,
    ∃ v ∈ phases p b₂ a₂ L, ∃ e : Fin L,
      ∀ i : Fin (L - 1), row p b₁ a₁ u (tick d i) = row p b₂ a₂ v (tick e i)

private instance (p b₁ a₁ b₂ a₂ L : ℕ) : Decidable (compatible p b₁ a₁ b₂ a₂ L) :=
  inferInstanceAs (Decidable (∀ u ∈ phases p b₁ a₁ L, ∀ d : Fin L,
    ∃ v ∈ phases p b₂ a₂ L, ∃ e : Fin L,
      ∀ i : Fin (L - 1), row p b₁ a₁ u (tick d i) = row p b₂ a₂ v (tick e i)))

private theorem transfer {p b₁ a₁ b₂ a₂ L : ℕ} {δ ε : ℝ} (hp : 0 < p)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hr₁ : 1 + δ / 8 = a₁ / (25 * (b₁ : ℝ))) (hr₂ : 1 + ε / 8 = a₂ / (25 * (b₂ : ℝ)))
    (h : compatible p b₁ a₁ b₂ a₂ L) {w : ℕ → Bool} :
    Observed δ L p w → Observed ε L p w := by
  rintro ⟨x, d, hd, hx⟩
  obtain ⟨u, hu, hxu⟩ := cover hp hb₁ hr₁ x L
  obtain ⟨v, _, e, he⟩ := h u hu ⟨d, hd⟩
  refine ⟨v / (50 * (b₂ : ℝ)), e, e.isLt, fun i hi ↦ ?_⟩
  have ht : tick d i < L := by unfold tick; split_ifs <;> omega
  have hh := (hxu _ ht).symm.trans (hx i hi)
  simpa [dropTick, realize hp hb₂ hr₂] using (he ⟨i, hi⟩).symm.trans hh

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
-- Check each finite inclusion for both clocks in the kernel.
private theorem survivor_collision :
    SameDeleted (-1 / 10) 0 5 4 ∧ SameDeleted (-1 / 10) 0 5 8 := by
  constructor <;> intro w
  · exact ⟨transfer (b₁ := 16) (a₁ := 395) (b₂ := 1) (a₂ := 25)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel),
      transfer (b₁ := 1) (a₁ := 25) (b₂ := 16) (a₂ := 395)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)⟩
  · exact ⟨transfer (b₁ := 16) (a₁ := 395) (b₂ := 1) (a₂ := 25)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel),
      transfer (b₁ := 1) (a₁ := 25) (b₂ := 16) (a₂ := 395)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide +kernel)⟩

/-- At nominal length five, drift minus one tenth and zero have equal survivor sets on both
clocks although their intact word sets differ. Through length four all calibrated drifts have
the same intact word sets on both clocks. -/
theorem first_merge :
    (SameDeleted (-1 / 10) 0 5 4 ∧ SameDeleted (-1 / 10) 0 5 8) ∧
    ¬ (SameWords (-1 / 10) 0 5 4 ∧ SameWords (-1 / 10) 0 5 8) ∧
    ∀ L ≤ 4, ∀ δ ε : ℝ, |δ| ≤ 1 / 10 → |ε| ≤ 1 / 10 →
      SameWords δ ε L 4 ∧ SameWords δ ε L 8 := by
  refine ⟨survivor_collision, ?_, ?_⟩
  · rw [full_iff (by decide) (by norm_num) (by norm_num)]
    norm_num [Matches]
  intro L hL δ ε hδ hε
  apply (full_iff (by omega) hδ hε).mpr
  unfold Matches
  repeat' apply And.intro
  all_goals omega

#print axioms first_merge

end DriftFirstMerge
