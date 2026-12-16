/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

open Finset Polynomial TDCSG.Walls TDCSG.Walls.SparsePower

namespace SparsePowerTests

/-- Signed positions, including every translated and rotated copy, with
a single upper constant and a matching obstruction at every tap. -/
theorem signed (s : Finset ℤ) :
    ∃ K : ℝ, 0 < K ∧ ∀ b ∈ s, ∀ a d : ℂ, d ≠ 0 →
      MaskPower.Control (s.image fun j : ℤ ↦ a + j * d) (a + b * d) s.card K ∧
        ∀ p < s.card, ∀ L : ℝ, 0 < L →
          ¬ MaskPower.Control (s.image fun j : ℤ ↦ a + j * d) (a + b * d) p L := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨1, one_pos, by simp⟩
  let l := s.min' hs
  let g (i : ℤ) := (i - l).toNat
  have hl (i) (hi : i ∈ s) : l ≤ i := min'_le _ _ hi
  have hi : Set.InjOn g s := by
    intro i hi j hj he
    have := hl i hi
    have := hl j hj
    unfold g at he
    omega
  have hc : (s.image g).card = s.card := card_image_of_injOn hi
  obtain ⟨K, hk, h⟩ := SparsePower.bound (s.image g)
  refine ⟨K, hk, ?_⟩
  intro b hb a d hd
  have hg (i : ℤ) (hi : i ∈ s) : a + l * d + g i * d = a + i * d := by
    rw [show (g i : ℂ) = ((i - l : ℤ) : ℂ) by
      rw [← Int.cast_natCast, show (g i : ℤ) = i - l from Int.toNat_of_nonneg
        (sub_nonneg.mpr (hl i hi))]]
    push_cast
    ring
  have he : (s.image g).image (fun j : ℕ ↦ a + l * d + j * d) =
      s.image fun j : ℤ ↦ a + j * d := by
    rw [image_image]
    exact image_congr hg
  rw [← he, ← hg b hb, ← hc]
  exact ⟨h _ (mem_image_of_mem g hb) _ _ hd, fun _ hp _ hL ↦
    lower_affine (mem_image_of_mem g hb) hd hp hL⟩

/-- A large gap and a nonreal step. The exponent counts only occupied slots. -/
theorem rotated : ∃ K : ℝ, 0 < K ∧ MaskPower.Control
    (({1, 5, 6, 17} : Finset ℕ).image fun j : ℕ ↦ 2 + j * Complex.I)
    (2 + 5 * Complex.I) 4 K := by
  obtain ⟨K, hk, h⟩ := SparsePower.bound {1, 5, 6, 17}
  refine ⟨K, hk, ?_⟩
  simpa [show ({1, 5, 6, 17} : Finset ℕ).card = 4 by decide] using
    h 5 (by decide) 2 Complex.I Complex.I_ne_zero

/-- Even repeated roots off the unit circle allow linear recovery. -/
theorem repeated : ∃ K : ℝ, 0 < K ∧ Estimate 1 K ((X - C 2) ^ 17) := by
  apply fixed_upper one_pos
  intro z hz he
  rw [pow_one, dvd_iff_isRoot, IsRoot.def, eval_pow, eval_sub, eval_X, eval_C] at he
  have h : z = 2 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero he)
  norm_num [h] at hz

/-- Several distinct unit roots permit power two. -/
theorem two_roots : ∃ K : ℝ, 0 < K ∧ Estimate 2 K ((X - C 1) * (X - C (-1))) := by
  apply fixed_upper (by decide)
  intro z hz he
  obtain ⟨Q, he⟩ := he
  have h := congrArg (fun p : ℂ[X] ↦ eval z (derivative p)) he
  norm_num [derivative_mul, derivative_pow] at h
  simp [h] at hz

end SparsePowerTests

#print axioms TDCSG.Walls.SparsePower.no_power
#print axioms TDCSG.Walls.SparsePower.factors
#print axioms TDCSG.Walls.SparsePower.neighborhood
#print axioms TDCSG.Walls.SparsePower.compact_upper
#print axioms TDCSG.Walls.SparsePower.fixed_upper
#print axioms TDCSG.Walls.SparsePower.bound
#print axioms SparsePowerTests.signed
#print axioms SparsePowerTests.rotated
#print axioms SparsePowerTests.repeated
#print axioms SparsePowerTests.two_roots
