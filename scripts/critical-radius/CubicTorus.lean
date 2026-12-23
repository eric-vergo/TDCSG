/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.CriticalRadius.CubicTorus
import TDCSG.CriticalRadius.CubicRankExample

/-!
# Fixed rotations on tiny tiles

Run `lake env lean -DwarningAsError=true scripts/critical-radius/CubicTorus.lean`.
-/

open Set Submodule TDCSG TDCSG.CriticalRadius TDCSG.Physics.SpinMask TDCSG.Walls.MixedSpelling
open Sturmian CubicTorus

namespace CubicTorusChecks

local notation "α" => CubicItinerary.alpha
local notation "S" => (1.623576155884373 : ℝ)

/-- One orbit at an explicit radius. The menu is legal on the closed tile,
and exactly one of its words stays in the half-open tile. -/
theorem seven_tile :
    ∃ (v w : ℂ) (W : Bool × Bool → Word), Placed 7 S 0 v w α W ∧
      (∀ z ∈ tile 0 v w, ∀ u ∈ tile 0 v w, dist z u < 10 ^ (-12 : ℤ)) ∧
      range (mark α (α ^ 2) 0 v w) ⊆ orbit 7 7 S S 0 ∧
      (∀ f, StrictMono f → Module.finrank ℚ
        (span ℚ (CubicItinerary.jumps (mark α (α ^ 2) 0 v w) f)) = 3) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        x • v + y • w ∈ closure (orbit 7 7 S S 0)) ∧
      (∀ z ∈ tile 0 v w, ∃! b, point 7 7 (W b) z ∈ tile 0 v w) := by
  obtain ⟨ha, hi, hk⟩ := CubicItinerary.alpha_spec
  obtain ⟨v, w, W, hl, h⟩ := seven α ha hi hk S (by norm_num) (10 ^ (-12 : ℤ)) (by positivity)
  refine ⟨v, w, W, h, fun _ hz _ hu ↦ (dist_le hz hu).trans_lt hl, h.orbit (by decide),
    h.rank.2, fun _ hx _ hy ↦ ?_, ?_⟩
  · simpa only [zero_add] using h.dense_orbit (by decide)
      (powers (by decide) (by decide) ha hk) hx hy
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨_, (h.return_iff hx hy _).mpr rfl, fun b ↦ (h.return_iff hx hy b).mp⟩

/-- At the double seam both coordinates wrap to zero. Closing the whole tile
would also admit the opposite corner and break uniqueness. -/
theorem double_seam {n : ℕ} {s a : ℝ} {p v w : ℂ} {W} (h : Placed n s p v w a W) :
    let z := p + (1 - a) • v + (1 - a ^ 2) • w
    point n n (W (true, true)) z = p ∧ point n n (W (false, false)) z = p + v + w ∧
      point n n (W (false, false)) z ∉ tile p v w := by
  obtain ⟨ha, ha'⟩ := h.angle
  have h₁ : 1 - a ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h₂ : 1 - a ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [h.shift]
    simp only [step, ↓reduceIte, sub_smul, one_smul]
    abel
  · rw [h.shift]
    simp only [step, Bool.false_eq_true, ↓reduceIte, sub_smul, one_smul]
    abel
  · rw [h.return_iff h₁ h₂]
    simp [branch]

/-- The existing dense no-line example has a gap for ordinary pairs, yet still
admits arbitrarily small independent sides with the prescribed combined shift. -/
theorem seven_gap :
    ∃ T : Finset ℂ, Module.finrank ℚ (span ℚ (T : Set ℂ)) = 4 ∧
      CubicRank.Gap (T : Set ℂ) α ∧ ∀ ε > (0 : ℝ),
        ∃ x y : ℂ, ‖x‖ + ‖y‖ < ε ∧ LinearIndependent ℝ ![x, y] ∧
          x ∈ span ℤ (T : Set ℂ) ∧ y ∈ span ℤ (T : Set ℂ) ∧
          α • x + α ^ 2 • y ∈ span ℤ (T : Set ℂ) := by
  obtain ⟨ha, -, hk⟩ := CubicItinerary.alpha_spec
  obtain ⟨T, ht, hr, -, hl⟩ := CubicRank.exists_dense_rank_four (N := 7) (by decide) (by decide)
  have he : span ℚ (T : Set ℂ) ≤ (cyclotomicField 7).toSubmodule := by
    apply span_le.mpr
    intro x hx
    obtain ⟨_, u, rfl, -⟩ := ht x hx
    exact u.2
  exact ⟨T, hr, (CubicRank.gap_iff_not_line (by decide) (by decide) ht ha hk).mpr hl,
    fun _ hε ↦ sides (by decide) (by decide) ha hk he hr.ge hl hε⟩

theorem seven_at_seed (ht : ¬ IsAlgebraic ℚ (criticalRadius 7)) {p : ℂ}
    (hp : (orbit 7 7 (criticalRadius 7) (criticalRadius 7) p).Infinite) :
    CubicItinerary.Common 7 (criticalRadius 7) p ∨ Common 7 (criticalRadius 7) p :=
  at_seed (by decide) (by decide) ht hp

end CubicTorusChecks

#print axioms CubicTorus.sides
#print axioms CubicTorus.Placed.return_iff
#print axioms CubicTorus.Placed.next
#print axioms CubicTorus.Placed.dense_orbit
#print axioms CubicTorus.stable
#print axioms CubicTorus.at_seed
#print axioms CubicTorus.trichotomy
#print axioms CubicTorus.seven
#print axioms CubicTorusChecks.seven_tile
#print axioms CubicTorusChecks.double_seam
#print axioms CubicTorusChecks.seven_gap
#print axioms CubicTorusChecks.seven_at_seed
