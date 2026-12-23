/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Downstream checks for the uniform crystal bounds -/

open TDCSG TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity
open TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.GrowthUpper

namespace GrowthUpperChecks

variable {z : ℂ} {w k : ℕ}

/-- At radius two, the projected width in the bound is exactly seven. -/
theorem triangular (z : ℂ) : (orbit 2 3 2 2 z).encard ≤ 384 := by
  have h := orbit_le (m := 2) (n := 3) (by decide) 2 z
  norm_num at h
  exact h

/-- A 49-dimensional claim would require at least 392 distinct sites. -/
theorem impossible (z : ℂ) : ¬ Carries (orbit 2 3 2 2 z) 49 := by
  rintro ⟨w, hf⟩
  have h := (hf.sites (by decide)).trans (triangular z)
  norm_num at h

/-- A nonintegral projected width rounds down. -/
theorem square (hf : Fits (orbit 4 4 (1 / 2) (1 / 2) z) w k) : k ≤ 12 := by
  by_cases hk : 2 ≤ k
  · have h := ENat.natCast_le_natCast.mp ((hf.sites hk).trans
      (orbit_le (by decide) _ _))
    have he : ⌊7 / 3 * (1 + 1 / 2 : ℝ)⌋₊ = 3 := by
      rw [Nat.floor_eq_iff (by norm_num)]
      norm_num
    rw [he] at h
    omega
  · omega

/-- Taking the larger radius works on either side. -/
theorem unequal {r s : ℝ} (hr : 0 ≤ r) (hs : s ≤ r) (hk : 2 ≤ k)
    (hf : Fits (orbit 3 6 s r z) w k) : (k : ℝ) ≤ 25 / 3 * (1 + r) ^ 2 := by
  simpa only [max_eq_right hs] using fits_le_max (by decide) (le_max_of_le_right hr) hk hf

/-- At negative radii the site count still holds, while a homogeneous real
bound in the enclosing radius alone could vanish. -/
theorem outside (z : ℂ) : (orbit 2 2 (-1) (-1) z).encard ≤ 6 ∧
    (0 : ℕ∞) < (orbit 2 2 (-1) (-1) z).encard := by
  have h := orbit_le (m := 2) (n := 2) (by decide) (-1) z
  norm_num at h
  exact ⟨h, Set.encard_pos.mpr ⟨z, mem_orbit_self _ _ _ _ _⟩⟩

end GrowthUpperChecks

#print axioms encard_of_affine
#print axioms orbit_le_max
#print axioms orbit_le
#print axioms fits_le_max
#print axioms fits_le
#print axioms GrowthUpperChecks.triangular
#print axioms GrowthUpperChecks.impossible
#print axioms GrowthUpperChecks.square
#print axioms GrowthUpperChecks.unequal
#print axioms GrowthUpperChecks.outside
