/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.CriticalRadius.CubicTorusRank

/-!
# Public checks for planar torus marks

Run `lake env lean -DwarningAsError=true scripts/critical-radius/CubicTorusRank.lean`.
-/

open Set Submodule TDCSG.CriticalRadius.Sturmian
open CubicTorus

namespace CubicTorusRankChecks

local notation "α" => CubicItinerary.alpha

private theorem alpha_coordinates : LinearIndependent ℚ ![(1 : ℝ), α, α ^ 2] := by
  apply LinearIndependent.of_comp (Complex.ofRealAm.restrictScalars ℚ).toLinearMap
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank]
  have he :
      range ((Complex.ofRealAm.restrictScalars ℚ).toLinearMap ∘ ![(1 : ℝ), α, α ^ 2]) =
        {1, (α : ℂ), (α : ℂ) ^ 2} := by
    ext
    simp [Set.range_comp]
    tauto
  rw [he, ← CubicRank.realField_eq_span (N := 7) (by decide) (by decide)
    CubicItinerary.alpha_spec.1 CubicItinerary.alpha_spec.2.2]
  exact (CubicRank.finrank_realField (N := 7) (by decide) (by decide)).symm

private theorem standard_sides : LinearIndependent ℝ ![(1 : ℂ), Complex.I] := by
  simpa only [Complex.coe_basisOneI] using Complex.basisOneI.linearIndependent

/-- The concrete sevenfold torus marks stay injective and have rank three even
on a subsequence with exponentially growing gaps. -/
theorem seven_sparse (p : ℂ) :
    Function.Injective (mark α (α ^ 2) p 1 Complex.I) ∧
      Module.finrank ℚ (span ℚ
        (CubicItinerary.jumps (mark α (α ^ 2) p 1 Complex.I) (fun n ↦ 2 ^ n))) = 3 := by
  have h := full (p := p) alpha_coordinates standard_sides
  exact ⟨h.1, h.2 _ (pow_right_strictMono₀ (by decide))⟩

/-- The span identity holds even when one side collapses. -/
theorem collapsed_side (p v : ℂ) {f : ℕ → ℕ} (hf : StrictMono f) :
    span ℚ (CubicItinerary.jumps (mark α (α ^ 2) p v 0) f) =
      span ℚ ({v, 0, α • v} : Set ℂ) := by
  simpa only [smul_zero, add_zero] using span_jumps alpha_coordinates p v 0 hf

/-- Without rational independence, even independent physical sides can fail to
generate the claimed span. -/
theorem zero_slopes :
    span ℚ (CubicItinerary.jumps (mark 0 0 0 1 Complex.I) id) ≠
      span ℚ ({1, Complex.I, (0 : ℂ)} : Set ℂ) := by
  intro h
  have h1 : (1 : ℂ) ∈ span ℚ ({1, Complex.I, (0 : ℂ)} : Set ℂ) := subset_span (by simp)
  rw [← h] at h1
  simp [mark, CubicItinerary.jumps] at h1

/-- A torus itinerary with both physical sides collapsed fails injectivity. -/
theorem zero_sides (a b : ℝ) (p : ℂ) : ¬ CubicItinerary.Full (mark a b p 0 0) := by
  intro h
  exact Nat.zero_ne_one (h.1 (by simp [mark]))

end CubicTorusRankChecks

#print axioms CubicTorus.span_jumps
#print axioms CubicTorus.full
#print axioms CubicTorusRankChecks.seven_sparse
#print axioms CubicTorusRankChecks.collapsed_side
#print axioms CubicTorusRankChecks.zero_slopes
#print axioms CubicTorusRankChecks.zero_sides
