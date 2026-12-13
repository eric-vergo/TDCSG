/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.BlockOrbit
import TDCSG.Walls.BlockCount

/-!
# Linear growth of synchronized pairs
-/

@[expose] public section

namespace TDCSG.Five.Label

/-- Every ordered pair of distinct points with equal stabilizers has
at most linear growth in the common word metric, at any radius. -/
theorem SameStabilizer.linear_growth {r : ℝ} {p q : ℂ}
    (h : SameStabilizer r p q) (hne : p ≠ q) :
    ∃ K : ℕ, ∀ M, (pairWordBall r p q M).Finite ∧ (pairWordBall r p q M).ncard ≤ K * (M + 1) := by
  apply h.linear_growth_of_slices
  intro d
  let v := dir d * (q - p)
  have hv : v ≠ 0 := mul_ne_zero (dir_ne_zero _) (sub_ne_zero.mpr hne.symm)
  obtain ⟨D, hD, C, hC, hline⟩ := h.pairSlice_projection hv
  refine exists_linear_bound (S := pairSlice r p q v) v hv p (max ‖p‖ (1 + r)) D C hD hC
    (fun _ _ hx ↦ norm_le_of_mem_pairSlice hx) ?_ hline
  intro M x hx
  obtain ⟨j, a, he, hu, -⟩ := h.affine_of_mem_pairWordBall (x := x) (y := x + v) (M := M) hx
  exact ⟨j, a, he, hu⟩

end TDCSG.Five.Label
