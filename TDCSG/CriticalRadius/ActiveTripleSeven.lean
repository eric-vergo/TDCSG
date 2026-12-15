/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.ActiveTripleField
import TDCSG.CriticalRadius.SevenFrontier
import TDCSG.Supercritical.QuadraticBounds

/-!
# Limits on reusing sevenfold witnesses at mixed orders
-/

@[expose] public section

open Complex Metric Set TDCSG.Supercritical

namespace TDCSG.CriticalRadius.ActiveTriple

open ProjectionHeight ReducedPair

variable {m n : ℕ} {M : Set Triple}

/-- A uniform obstruction, including when both orders are multiples of seven. -/
theorem below_seven (hm : 180 ≤ m) (hn : 180 ≤ n) :
    firstRadius m n < firstRadius 7 7 := by
  obtain ⟨_, hf, hu⟩ := quadratic_thresholds (m := m) (n := n) (by omega) (by omega)
  rw [firstRadius_eq_criticalRadius]
  refine (hf.trans hu).trans_lt (lt_trans ?_ Seven.frontier_lt_criticalRadius)
  have hl : (180 : ℝ) ≤ ↑(min m n) := by exact_mod_cast le_min hm hn
  have hp : (0 : ℝ) < ↑(min m n) := by linarith
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
  nlinarith

/-- Any model that still registers unbounded sevenfold frame counts is too large. -/
theorem no_fit_of_seven (hm : 180 ≤ m) (hn : 180 ≤ n) (h : Registered 7 7 M) :
    ¬ Fits M (firstRadius m n) := by
  intro hs
  exact (below_seven hm hn).not_ge (h.first_le (by unfold Admissible; decide) hs)

/-- Even one supporting limit from the sevenfold critical ray obstructs such a fit. -/
theorem no_seven_limit (hm : 180 ≤ m) (hn : 180 ≤ n) (hs : Fits M (firstRadius m n))
    {p : ℂ} {a : ActiveFrameRay 7 7 p (firstRadius 7 7)} {s : ℕ → ℕ} {x : Triple}
    (hx : Along a s x) (f : ℂ ≃ᵢ ℂ) : f ∘ x ∉ M := by
  intro h
  obtain ⟨q, hq⟩ := hs _ h
  obtain ⟨j, hj⟩ := (hx.tight (by unfold Admissible; decide)).1 (f.symm q)
  rw [← f.dist_eq, f.apply_symm_apply] at hj
  exact (below_seven hm hn).not_ge (hj.trans (mem_closedBall.mp (hq ⟨j, rfl⟩)))

end TDCSG.CriticalRadius.ActiveTriple

end
