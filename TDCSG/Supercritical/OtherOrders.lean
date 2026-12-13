/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.FirstRadius
public import TDCSG.Supercritical.FiveEndpoint
import TDCSG.CriticalRadius.Statements

/-!
# Bounds for other orders

The known first radii at orders eight, ten and twelve are below two. Positive multiples
inherit density from divisors. In the opposite direction, a third-turn generator forces
a finite orbit of the other centre until the other disk reaches the two remaining vertices
of its equilateral triangle.
-/

public section

open Complex Metric Set
open scoped Real goldenRatio

namespace TDCSG.Supercritical

variable {m n M N : ℕ} {r : ℝ}

theorem firstRadius_eight_lt_superRadius : firstRadius 8 8 < superRadius 8 8 := by
  rw [firstRadius_eq_criticalRadius]
  refine CriticalRadius.criticalRadius_eight_le.trans_lt
    (lt_of_lt_of_le ?_ (two_le_superRadius (by unfold Admissible; decide)))
  rw [Real.sqrt_lt' (by norm_num)]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

theorem firstRadius_ten_lt_superRadius : firstRadius 10 10 < superRadius 10 10 := by
  rw [firstRadius_eq_criticalRadius]
  refine CriticalRadius.criticalRadius_ten_le.trans_lt
    (lt_of_lt_of_le ?_ (two_le_superRadius (by unfold Admissible; decide)))
  rw [Real.sqrt_lt' (by norm_num)]
  linarith [Real.goldenRatio_pos]

theorem firstRadius_twelve_lt_superRadius : firstRadius 12 12 < superRadius 12 12 := by
  rw [firstRadius_eq_criticalRadius]
  refine CriticalRadius.criticalRadius_twelve_le.trans_lt
    (lt_of_lt_of_le ?_ (two_le_superRadius (by unfold Admissible; decide)))
  rw [Real.sqrt_lt' (by norm_num)]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]

private theorem diskPerm_pow_of_dvd (hm : m ∣ M) (hM : M ≠ 0) (c : ℂ) (r : ℝ) :
    ∃ k : ℕ, diskPerm m c r = diskPerm M c r ^ k := by
  obtain ⟨k, rfl⟩ := hm
  have ⟨hm₀, hk₀⟩ := mul_ne_zero_iff.mp hM
  refine ⟨k, ?_⟩
  ext x
  rw [Equiv.Perm.coe_pow, diskPerm_apply, show ⇑(diskPerm (m * k) c r) =
    diskRotation (m * k) c r from rfl]
  by_cases hx : x ∈ closedBall c r
  · rw [diskRotation_of_mem hx, iterate_diskRotation_of_mem hx, iterate_rotation, rotation,
      ← exp_nat_mul, Nat.cast_mul]
    congr 3
    field_simp
  · rw [diskRotation_of_notMem hx, iterate_diskRotation_of_notMem hx]

/-- Raising each order to a positive multiple enlarges the group. -/
theorem GG_le_of_dvd (hm : m ∣ M) (hn : n ∣ N) (hM : M ≠ 0) (hN : N ≠ 0) (s t : ℝ) :
    GG m n s t ≤ GG M N s t := by
  obtain ⟨i, hi⟩ := diskPerm_pow_of_dvd hm hM leftCenter s
  obtain ⟨j, hj⟩ := diskPerm_pow_of_dvd hn hN rightCenter t
  rw [GG_eq_closure, Subgroup.closure_le]
  rintro g (rfl | hg)
  · unfold permA
    rw [hi]
    exact pow_mem (permA_mem_GG M N s t) i
  · rw [mem_singleton_iff] at hg
    rw [hg, permB, hj]
    exact pow_mem (permB_mem_GG M N s t) j

theorem AllDense.of_dvd (h : AllDense m n r (closedUnion r))
    (hm : m ∣ M) (hn : n ∣ N) (hM : M ≠ 0) (hN : N ≠ 0) :
    AllDense M N r (closedUnion r) := by
  refine ⟨h.1, fun p hp ↦ (h.2 p hp).trans (closure_mono ?_)⟩
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g, GG_le_of_dvd hm hn hM hN _ _ hg, rfl⟩

/-- The sharp fivefold bound suffices for every pair of positive multiples of five. -/
theorem allDense_of_five_dvd (hm : 5 ∣ m) (hn : 5 ∣ n) (hm₀ : m ≠ 0) (hn₀ : n ≠ 0)
    (hr : 2 * √(4 - √5) ≤ r) : AllDense m n r (closedUnion r) := by
  rw [← necklaceRadius_five] at hr
  exact (allDense_necklaceRadius_five.mono_radius (by decide) (by decide) (by decide)
    two_lt_necklaceRadius_five.le hr).of_dvd hm hn hm₀ hn₀

private theorem third_dist {c d : ℂ} (hcd : dist d c = 2) :
    dist (rotation 3 c d) d = 2 * √3 := by
  let w := exp (-(2 * π * I / (3 : ℕ)))
  have hre : w.re = -(1 / 2) := by
    rw [show w = exp (((-(2 * (π / 3)) : ℝ) : ℂ) * I) by unfold w; push_cast; ring_nf,
      exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_two_mul, Real.cos_pi_div_three]
    norm_num
  have hw : ‖w - 1‖ = √3 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq,
      show ‖w‖ = 1 from norm_exp_rotationAngle 3]
    simp [hre]
    ring_nf
  rw [dist_eq_norm] at hcd
  rw [dist_eq_norm, show rotation 3 c d - d = (w - 1) * (d - c) by unfold rotation w; ring,
    norm_mul, hcd, hw, mul_comm]

private theorem third_triangle {c d : ℂ} (hcd : dist d c = 2) (hr : r < 2 * √3) (k : ℕ) :
    ∃ S : Set ℂ, S.Finite ∧ d ∈ S ∧ diskPerm 3 c r ∈ preserving S ∧
      diskPerm k d r ∈ preserving S := by
  let f := rotation 3 c
  have hf : f (f (f d)) = d := congrFun (iterate_rotation_self (by decide : 3 ≠ 0) c) d
  have h₁ : dist (f d) d = 2 * √3 := third_dist hcd
  have h₂ : dist (f (f d)) d = 2 * √3 := by
    have he : dist (f (f (f d))) (f d) = dist (f (f d)) d :=
      (rotationIsometry 3 c).isometry.dist_eq _ _
    rwa [hf, dist_comm, h₁, eq_comm] at he
  let S := ({d, f d, f (f d)} : Set ℂ)
  have hS : S.Finite := ((finite_singleton _).insert _).insert _
  refine ⟨S, hS, .inl rfl, diskPerm_mem_preserving_of_finite hS ?_,
    diskPerm_mem_preserving_of_finite hS ?_⟩
  · rintro x (rfl | rfl | h) _
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · rw [mem_singleton_iff] at h
      exact .inl (h ▸ hf)
  · rintro x (rfl | rfl | h) hx
    · exact .inl (rotation_self k _)
    · exact absurd (h₁.symm.trans_le (mem_closedBall.mp hx)) hr.not_ge
    · rw [mem_singleton_iff] at h
      exact absurd (h₂.symm.trans_le (mem_closedBall.mp (h ▸ hx))) hr.not_ge

/-- A third-turn generator forces the supercritical radius to be at least twice
the square root of three, independently of the other order. -/
theorem two_mul_sqrt_three_le_superRadius (h : Admissible m n) (h₃ : m = 3 ∨ n = 3) :
    2 * √3 ≤ superRadius m n := by
  have hall := allInfinite_superRadius h
  have hp : 0 ≤ superRadius m n := by linarith [two_le_superRadius h]
  have hd : dist rightCenter leftCenter = 2 := by
    norm_num [dist_eq_norm, rightCenter, leftCenter, ← two_mul]
  by_contra! hr
  rcases h₃ with rfl | rfl
  · obtain ⟨S, hS, hs, hA, hB⟩ := third_triangle hd hr n
    exact hall.2 _ (.inr (mem_closedBall_self hp)) (hS.subset (orbit_subset hs hA hB))
  · obtain ⟨S, hS, hs, hB, hA⟩ := third_triangle ((dist_comm _ _).trans hd) hr m
    exact hall.2 _ (.inl (mem_closedBall_self hp)) (hS.subset (orbit_subset hs hA hB))

end TDCSG.Supercritical
