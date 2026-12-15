/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-!
# Independent controls for the polynomial power-orbit theorems
-/

namespace MahlerReview

open Polynomial TDCSG.Continuation.Mahler TDCSG.Continuation.PrincipalFloor

/-- Base three gives a noncoboundary of degree three that also vanishes at one. -/
theorem mixed_not_coboundary :
    ¬ ∃ q : ℚ[X], X + X ^ 2 - C 2 * X ^ 3 = q - q.comp (X ^ 3) := by
  rintro ⟨q, hq⟩
  let r : ℚ[X] := X + X ^ 2 - C 2 * X ^ 3
  have hc₃ : r.coeff 3 = -2 := by
    norm_num [r, coeff_sub, coeff_add, coeff_X, coeff_X_pow, coeff_mul_X_pow']
  have hle : r.natDegree ≤ 3 := by
    apply (natDegree_sub_le ..).trans (max_le _ _)
    · exact natDegree_add_le_of_le (m := 3) (n := 3) (by simp) (by simp)
    · exact (natDegree_mul_le ..).trans (by simp)
  have hr : r ≠ 0 := fun h ↦ by norm_num [h] at hc₃
  have hd : r.natDegree = 3 := hle.antisymm (le_natDegree_of_ne_zero (by rw [hc₃]; norm_num))
  have hq₁ := (natDegree_coboundary (by decide) hr hq).1
  rw [hd] at hq₁
  have hc : q.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have he : (q.comp (X ^ 3)).coeff 2 = 0 := by
    rw [← expand_eq_comp_X_pow, coeff_expand (by decide : 0 < 3)]
    norm_num
  have h := congrArg (fun p : ℚ[X] ↦ p.coeff 2) hq
  norm_num [coeff_sub, coeff_add, coeff_X, coeff_X_pow, coeff_mul_X_pow', hc, he] at h

/-- The noncoboundary test applies even when degree and evaluation at one give no obstruction. -/
theorem mixed_value {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (ha : IsAlgebraic ℚ x) :
    Transcendental ℚ (weighted 3 (X + X ^ 2 - C 2 * X ^ 3) x) := by
  have hr : (X + X ^ 2 - C 2 * X ^ 3 : ℚ[X]).coeff 0 = 0 := by
    norm_num [coeff_sub, coeff_add, coeff_X_pow, coeff_mul_X_pow']
  exact fun h ↦ mixed_not_coboundary ((isAlgebraic_weighted_iff (by decide) hr hx ha).mp h)

/-- The limiting comparison polynomial hits the orbit of the collision threshold exactly once. -/
theorem threshold_hits :
    {j : ℕ | (C (1 - X ^ 2 : ℚ[X]) * X - C X : (ℚ[X])[X]).eval₂
        (aeval (threshold ^ 2 ^ j)).toRingHom (trail 2 X threshold (dyadic threshold) j) = 0} =
      {0} := by
  have hw (t : ℝ) : weighted 2 X t = dyadic t := by simp [weighted, dyadic]
  ext j
  rw [Set.mem_singleton_iff]
  change _ = 0 ↔ j = 0
  rw [← hw threshold, trail_weighted (by decide) coeff_X_zero threshold_mem, hw]
  let t := threshold ^ 2 ^ j
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := powerOrbit_mem threshold_mem (by decide) j
  have hd : 1 - t ^ 2 ≠ 0 :=
    sub_ne_zero.mpr (pow_lt_one₀ ht.1.le ht.2 (by decide : 2 ≠ 0)).ne'
  simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, eval₂_one,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub, map_one, map_pow,
    aeval_X, sub_eq_zero]
  change (1 - t ^ 2) * dyadic t = t ↔ j = 0
  rw [mul_comm, ← eq_div_iff hd, dyadic_eq_iff ht]
  change threshold ^ 2 ^ j = threshold ↔ j = 0
  nth_rw 2 [← pow_one threshold]
  rw [(pow_right_strictAnti₀ threshold_mem.1 threshold_mem.2).injective.eq_iff]
  rw [← pow_zero (2 : ℕ)]
  exact (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective.eq_iff

/-- A transcendental shift keeps the hit set finite even for a polynomial difference. -/
theorem finite_hits_transcendental_shift {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    {P : (ℚ[X])[X]} (hP : P ≠ 0) :
    {j | P.eval₂ (aeval (x ^ 3 ^ j)).toRingHom
      (trail 3 (X - X ^ 3) x (x + threshold) j) = 0}.Finite := by
  by_contra h
  have hr : (X - X ^ 3 : ℚ[X]).coeff 0 = 0 := by norm_num [coeff_sub, coeff_X_pow]
  have he : (X - X ^ 3 : ℚ[X]) = X - X.comp (X ^ 3) := by rw [X_comp]
  have ht : zeroTail 3 (X - X ^ 3) x (x + threshold) P :=
    Filter.Eventually.of_forall (all_of_infinite_hits (by decide) hr hx h)
  apply transcendental_threshold
  simpa using ht.algebraic_sub (by decide) hx hP he

#print axioms auxiliary_sharp
#print axioms power_bound
#print axioms exists_zeroTail_iff
#print axioms all_of_infinite_hits
#print axioms isAlgebraic_weighted_iff
#print axioms transcendental_threshold
#print axioms mixed_value
#print axioms threshold_hits
#print axioms finite_hits_transcendental_shift

end MahlerReview
