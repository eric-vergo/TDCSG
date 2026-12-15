/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarExceptionalOrbitFourArithmetic
public import TDCSG.Walls.StarModelControls

/-!
# The unique exceptional fivefold orbit at radius four

The contact offsets reduce to translates of four real points. The two
interior points have a common strict perturbation of all contacts.
The outer tips lie in one orbit and certify failure in all five charts.
-/

public section

open Set Metric
open TDCSG.CriticalRadius TDCSG.Supercritical TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.OrbitMeter TDCSG.Walls.OrbitRow
open scoped goldenRatio

namespace TDCSG.Walls.StarModel.Four

local notation "T" => seedThreshold 5
local notation "O" => orbit 5 5 4 4

variable {x z : ℂ} {i : Fin 5} {a : Label}

private theorem strict_left (h : ‖z + 1‖ < 4) : T z < 4 := by
  have hs : necklaceRadius 5 < 4 := by
    rw [necklaceRadius_five]
    have h : Real.sqrt (4 - Real.sqrt 5) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]
    linarith
  let r := max (necklaceRadius 5) ‖z + 1‖
  have hR := criticalRadius_five_lt_necklaceRadius.le.trans (le_max_left _ ‖z + 1‖)
  suffices z ∈ closedSublevel r from lt_of_le_of_lt this (max_lt hs h)
  rw [(closedSublevel_eq_closedUnion_iff hR).mpr (le_max_left ..)]
  left
  rw [leftDisk, mem_closedBall, dist_eq_norm, leftCenter, sub_neg_eq_add]
  exact le_max_right ..

private theorem strict_right (h : ‖z - 1‖ < 4) : T z < 4 := by
  rw [← seedThreshold_neg z]
  apply strict_left
  rwa [show -z + 1 = -(z - 1) by ring, norm_neg]

private theorem negative_real {j : Fin 5} (he : z = 4 * dir j) (h : 4 < ‖z - 2‖) :
    z.re ≤ -1 := by
  have hn : ‖z‖ = 4 := by rw [he, norm_mul, norm_dir]; norm_num
  have ht : 4 ^ 2 < ‖z - 2‖ ^ 2 := by gcongr
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, hn] at ht
  norm_num at ht
  have hp : 3 / 2 < φ := by
    rw [Real.goldenRatio]
    have h : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  rw [he] at ht ⊢
  norm_num at ht ⊢
  have he' : (dir j).re = 1 ∨ (dir j).re = (φ - 1) / 2 ∨ (dir j).re = -φ / 2 := by
    fin_cases j
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by simpa [dir] using re_zeta))
    · exact Or.inr (Or.inr re_zeta_sq)
    · exact Or.inr (Or.inr re_zeta_pow_three)
    · exact Or.inr (Or.inl re_zeta_pow_four)
  rcases he' with h | h | h <;> linarith

private theorem push_three (ha : weight a = 0) (he : T (3 + 2 * proj a) = 4)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) : T (3 + 2 * proj a + t) < 4 := by
  let z := 3 + 2 * proj a
  have hR : 4 < ‖z - 1‖ := by
    by_contra! h
    have h₁ : ‖z - 1‖ = 4 := h.eq_of_not_lt fun h' ↦ he.not_lt (strict_right h')
    rw [show z - 1 = 2 * proj (a + basis 0) by
      dsimp [z]; rw [map_add, proj_basis, dir_zero]; ring, norm_mul, Complex.norm_two] at h₁
    have h₂ := (radius_two (a := a + basis 0) (Or.inl (by simp [ha])) (by linarith)).1
    norm_num [ha] at h₂
  have hl : ‖z + 1‖ = 4 := by
    refine le_antisymm ?_ (le_of_not_gt fun h ↦ he.not_lt (strict_left h))
    rcases closedSublevel_subset_closedUnion 4 he.le with h | h
    · simpa only [leftDisk, mem_closedBall, dist_eq_norm, leftCenter, sub_neg_eq_add]
        using (show z ∈ leftDisk 4 from h)
    · exact (hR.not_ge (by rw [← dist_eq_norm]; exact mem_closedBall.mp h)).elim
  have hv : z + 1 = 2 * proj (a + (2 : ℤ) • basis 0) := by
    dsimp [z]
    rw [map_add, map_zsmul, proj_basis, dir_zero, zsmul_eq_mul]
    norm_num
    ring
  have h₂ : ‖proj (a + (2 : ℤ) • basis 0)‖ = 2 := by
    rw [hv, norm_mul, Complex.norm_two] at hl
    linarith
  obtain ⟨_, j, hj⟩ := radius_two (Or.inr (by
    rw [map_add, ha, map_zsmul, weight_basis]; norm_num)) h₂
  have hneg := negative_real (z := z + 1) (j := j) (by rw [hv, hj]; ring)
    (by rw [show z + 1 - 2 = z - 1 by ring]; exact hR)
  apply strict_left
  change ‖z + t + 1‖ < 4
  rw [add_right_comm]
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq, hl]
  norm_num at hneg ⊢
  nlinarith [mul_le_mul_of_nonneg_right hneg ht.le]

/-- Both interior candidates admit arbitrarily small strict shifts of every
contact. This still holds after recentering on any occupied label. -/
theorem joint_of_three (ha : weight a = 0) (he : endpoint x i a = 3 ∨ endpoint x i a = -3) :
    Joint 4 x i := by
  intro ε hε
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hε zero_lt_one)
  obtain ⟨htε, ht₁⟩ := lt_min_iff.mp ht'
  rcases he with he | he
  · refine ⟨t, by rwa [Complex.norm_of_nonneg ht.le], fun b hb h ↦ ?_⟩
    have e : endpoint x i b = 3 + 2 * proj (b - a) := by
      rw [← he, ← endpoint_add, add_sub_cancel]
    rw [e] at h ⊢
    exact push_three (by simp [ha, hb]) h ht ht₁
  · refine ⟨-(t : ℂ), by rwa [norm_neg, Complex.norm_of_nonneg ht.le], fun b hb h ↦ ?_⟩
    have e : endpoint x i b = -(3 + 2 * proj (a - b)) := by
      rw [endpoint, map_sub]
      rw [endpoint] at he
      linear_combination he
    rw [e, seedThreshold_neg] at h
    rw [e, ← neg_add, seedThreshold_neg]
    exact push_three (by simp [ha, hb]) h ht ht₁

/-- Each nonrepetitive chart contains the right tip. -/
theorem not_repetitive_iff_tip (hx : T x ≤ 4) :
    ¬ IsRepetitive (sample x i 4) ↔ ∃ a : Label, weight a = 0 ∧ endpoint x i a = 5 := by
  rw [repetitive_iff_joint critical_lt_four hx]
  refine ⟨fun h ↦ ?_, fun ⟨_, ha, he⟩ ↦ not_joint_of_tip ha he⟩
  obtain ⟨A, hf, -, hw, hm, hp⟩ := minimum_of_not_repetitive critical_lt_four hx
    (mt (repetitive_iff_joint critical_lt_four hx i).mp h)
  have hs : ConjugateRadius 4 4 := by simpa using conjugateRadius_natCast 4
  obtain ⟨z, hz, a, ha, he⟩ :=
    minimizing_offset (p := dir i * (x + 1) - 1) critical_lt_four hs hf hw hm hp
  obtain ⟨j, hj⟩ := contact_direction hz
  let d := (2 : ℤ) • (basis 0 - basis j)
  have hd : weight d = 0 := by
    rw [show d = _ from rfl, map_zsmul, map_sub, weight_basis, weight_basis, sub_self, smul_zero]
  have hd' : 2 * proj d = 4 - 4 * dir j := by
    rw [show d = _ from rfl, map_zsmul, map_sub, proj_basis, proj_basis, dir_zero, zsmul_eq_mul]
    norm_num
    ring
  have h₁ : endpoint x i (a + d) = endpoint x i a + (4 - 4 * dir j) := by
    rw [endpoint_add, hd']
  have h₂ : endpoint x i (a - d) = endpoint x i a - (4 - 4 * dir j) := by
    rw [sub_eq_add_neg, endpoint_add, map_neg, mul_neg, hd', ← sub_eq_add_neg]
  change endpoint x i a = z - 1 ∨ endpoint x i a = z + 1 at he
  rcases hj with rfl | rfl <;> rcases he with he | he
  · exact (h (joint_of_three (a := a + d) (by simp [ha, hd])
      (Or.inl (by rw [h₁, he]; ring)))).elim
  · exact ⟨a + d, by simp [ha, hd], by rw [h₁, he]; ring⟩
  · refine ⟨a - d + cosetOffset, by simp [ha, hd, weight_cosetOffset], ?_⟩
    rw [endpoint_add, h₂, he, proj_cosetOffset]
    ring
  · exact (h (joint_of_three (a := a - d) (by simp [ha, hd])
      (Or.inr (by rw [h₂, he]; ring)))).elim

/-- The single ordered pair is a complete test at four, without labels. -/
theorem not_repetitive_iff_pair (hx : T x ≤ 4) :
    ¬ IsRepetitive (sample x i 4) ↔
      ∃ t, t ∈ sample x i 4 ∧ t - internal cosetOffset ∈ sample x i 4 := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := (not_repetitive_iff_tip hx).mp h
    exact ⟨_, (tip_pair_iff hx i ha).mpr he⟩
  · rintro ⟨t, ht⟩ hs
    exact pair_forbidden_four hx hs t ht

/-- Every chart of the orbit of five fails. All other eligible charts repeat. -/
theorem not_repetitive_iff_orbit (hx : T x ≤ 4) (i : Fin 5) :
    ¬ IsRepetitive (sample x i 4) ↔ O x = O 5 := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := (not_repetitive_iff_tip hx).mp h
    have hm := (endpoint_mem_orbit_iff critical_lt_four hx i ha).mpr
      (by rw [he, threshold_five])
    rw [he] at hm
    exact (orbit_eq_of_mem hm).symm
  · intro h
    obtain ⟨j, u, he⟩ := (orbit_eq_iff critical_lt_four critical_lt_four hx threshold_five.le
      (not_relativelyDense_of_bounded Bornology.isBounded_empty) i).mp ⟨rfl, h⟩
    simp only [sdiff_empty] at he
    let a := (3 : ℤ) • (basis 0 - basis j)
    have ha : weight a = 0 := by
      rw [show a = _ from rfl, map_zsmul, map_sub, weight_basis, weight_basis, sub_self, smul_zero]
    have ht : endpoint 5 j a = 5 := by
      rw [endpoint, show a = _ from rfl, map_zsmul, map_sub, proj_basis, proj_basis,
        dir_zero, zsmul_eq_mul]
      norm_num
      ring
    obtain ⟨h₁, h₂⟩ := (tip_pair_iff threshold_five.le j ha).mpr ht
    rw [← he] at h₁ h₂
    obtain ⟨t, h₁, ht⟩ := h₁
    obtain ⟨v, h₂, hv⟩ := h₂
    apply (not_repetitive_iff_pair hx).mpr
    refine ⟨t, h₁, ?_⟩
    rwa [show t - internal cosetOffset = v by linear_combination ht - hv]

/-- There is exactly one exceptional physical orbit. -/
theorem exceptionalOrbits_eq : exceptionalOrbits 4 = {O 5} := by
  ext S
  constructor
  · rintro ⟨x, hx, rfl, i, h⟩
    exact (not_repetitive_iff_orbit hx i).mp h
  · rintro rfl
    exact ⟨5, threshold_five.le, rfl, 0, exceptional_four.2⟩

/-- There is exactly one exceptional chart up to internal translation. -/
theorem exceptionalClasses_eq :
    exceptionalClasses 4 = {translates (sample 5 0 4)} := by
  ext C
  constructor
  · rintro ⟨x, hx, i, hi, rfl⟩
    obtain ⟨a, ha, he⟩ := (not_repetitive_iff_tip hx).mp hi
    rw [mem_singleton_iff, sample_recenter critical_lt_four hx i ha, translates_shift, he,
      sample_eq_row critical_lt_four threshold_five.le]
    simp
  · rintro rfl
    exact ⟨5, threshold_five.le, 0, exceptional_four.2, rfl⟩

end TDCSG.Walls.StarModel.Four
