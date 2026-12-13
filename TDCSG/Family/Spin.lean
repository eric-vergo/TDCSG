/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Attainment

/-!
# Spin parameters for disk rotations

A complex parameter `w` encodes a disk of radius `‖w‖ ^ 2` and a rotation multiplier equal
to the square of its unit phase. The encoding `encode n r` recovers the rotation of order
`n` at every nonnegative radius `r`.
-/

public section

open Complex Equiv Metric

namespace TDCSG.Family

open Classical in
/-- The unit phase of a complex spin parameter, with phase `1` at the origin. -/
@[expose]
noncomputable def phase (w : ℂ) : ℂ :=
  if w = 0 then 1 else w / (‖w‖ : ℂ)

/-- The phase has norm one, including at the origin. -/
@[simp]
theorem norm_phase (w : ℂ) : ‖phase w‖ = 1 := by
  by_cases hw : w = 0
  · simp [phase, hw]
  · rw [phase, ite_eq_right hw, norm_div, Complex.norm_of_nonneg (norm_nonneg w),
      div_self (norm_ne_zero_iff.2 hw)]

/-- The phases of opposite spin parameters have the same square. -/
@[simp]
theorem phase_neg_sq (w : ℂ) : phase (-w) ^ 2 = phase w ^ 2 := by
  by_cases hw : w = 0
  · simp [hw]
  · simp [phase, hw, neg_div]

/-- The global rotation specified by a spin parameter. -/
private noncomputable def spinIsometry (c w : ℂ) : ℂ ≃ᵢ ℂ := by
  have hnorm : ‖phase w ^ 2‖ = 1 := by simp [norm_pow]
  have hne : phase w ^ 2 ≠ 0 := by
    intro h
    simp [h] at hnorm
  exact
    { toFun := fun z ↦ c + phase w ^ 2 * (z - c)
      invFun := fun z ↦ c + (phase w ^ 2)⁻¹ * (z - c)
      left_inv := fun z ↦ by simp [hne]
      right_inv := fun z ↦ by simp [hne]
      isometry_toFun := Isometry.of_dist_eq fun z₁ z₂ ↦ by
        simp only [dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub, norm_mul,
          hnorm, one_mul, sub_sub_sub_cancel_right] }

/-- Rotate the closed disk of radius `‖w‖ ^ 2` about `c` by the multiplier `phase w ^ 2`.
Every point outside the disk is fixed. -/
noncomputable def spinPerm (c w : ℂ) : Perm ℂ :=
  ballPerm c (‖w‖ ^ 2) (ballRestrict (spinIsometry c w) (by
    change c + phase w ^ 2 * (c - c) = c
    simp) _)

/-- On its disk a spin permutation acts as the corresponding rotation. -/
theorem spinPerm_apply_of_mem {c w z : ℂ} (hz : z ∈ closedBall c (‖w‖ ^ 2)) :
    spinPerm c w z = c + phase w ^ 2 * (z - c) := by
  rw [spinPerm, ballPerm_ballRestrict_apply_of_mem _ _ hz]
  rfl

/-- Every point outside the disk of a spin permutation is fixed. -/
theorem spinPerm_apply_of_notMem {c w z : ℂ} (hz : z ∉ closedBall c (‖w‖ ^ 2)) :
    spinPerm c w z = z :=
  ballPerm_apply_of_notMem _ hz

open Classical in
/-- Pointwise formula for the spin permutation. -/
theorem spinPerm_apply (c w z : ℂ) :
    spinPerm c w z = if z ∈ closedBall c (‖w‖ ^ 2) then c + phase w ^ 2 * (z - c) else z := by
  split_ifs with hz
  · exact spinPerm_apply_of_mem hz
  · exact spinPerm_apply_of_notMem hz

/-- The disk of a spin parameter, expressed by a squared-distance inequality. -/
theorem mem_closedBall_spinRadius_iff (c w z : ℂ) :
    z ∈ closedBall c (‖w‖ ^ 2) ↔ normSq (z - c) ≤ normSq w ^ 2 := by
  rw [mem_closedBall, dist_eq_norm, normSq_eq_norm_sq, normSq_eq_norm_sq]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (sq_nonneg _) two_ne_zero).symm

/-- A spin permutation preserves membership in its disk. -/
theorem spinPerm_apply_mem_iff (c w z : ℂ) :
    spinPerm c w z ∈ closedBall c (‖w‖ ^ 2) ↔ z ∈ closedBall c (‖w‖ ^ 2) :=
  ballPerm_apply_mem_iff _ _

/-- A spin permutation is invariant under negation of its spin parameter. -/
@[simp]
theorem spinPerm_neg (c w : ℂ) : spinPerm c (-w) = spinPerm c w := by
  classical
  refine Perm.ext fun z ↦ ?_
  simp only [spinPerm_apply, phase_neg_sq]
  exact if_congr (by rw [norm_neg]) rfl rfl

/-- The zero spin parameter gives the identity permutation. -/
@[simp]
theorem spinPerm_zero (c : ℂ) : spinPerm c 0 = 1 := by
  exact Perm.ext fun z ↦ by simp [spinPerm_apply, phase]

/-- Encode the order `n` and radius `r` by the square root of the radius and the half-angle. -/
@[expose]
noncomputable def encode (n : ℕ) (r : ℝ) : ℂ :=
  (Real.sqrt r : ℂ) * exp (-(Real.pi * I / n))

/-- The encoding at radius zero is the zero parameter. -/
@[simp]
theorem encode_zero (n : ℕ) : encode n 0 = 0 := by
  simp [encode]

/-- The norm of the encoding is the square root of the radius. -/
theorem norm_encode (n : ℕ) (r : ℝ) : ‖encode n r‖ = Real.sqrt r := by
  have harg : -(Real.pi * I / n) = ((-(Real.pi / n) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [encode, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg r), harg,
    norm_exp_ofReal_mul_I, mul_one]

/-- The square of the norm recovers the nonnegative radius of the encoded disk. -/
theorem norm_encode_sq (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : ‖encode n r‖ ^ 2 = r := by
  rw [norm_encode, Real.sq_sqrt hr]

/-- At positive radius the phase of the encoding is the half-angle exponential. -/
theorem phase_encode (n : ℕ) {r : ℝ} (hr : 0 < r) :
    phase (encode n r) = exp (-(Real.pi * I / n)) := by
  have hsqrt : (Real.sqrt r : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hr).ne'
  have hencode : encode n r ≠ 0 := mul_ne_zero hsqrt (exp_ne_zero _)
  rw [phase, ite_eq_right hencode, norm_encode, encode]
  exact mul_div_cancel_left₀ _ hsqrt

/-- The encoded spin permutation is the original disk rotation for each nonnegative radius. -/
theorem spinPerm_encode (c : ℂ) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    spinPerm c (encode n r) = diskPerm n c r := by
  classical
  rcases hr.eq_or_lt with rfl | hr
  · rw [encode_zero, spinPerm_zero]
    refine Perm.ext fun z ↦ ?_
    by_cases hz : z = c <;> simp [diskRotation, hz]
  · have hphase : phase (encode n r) ^ 2 = exp (-(2 * Real.pi * I / n)) := by
      rw [phase_encode n hr, ← exp_nat_mul]
      congr 1
      push_cast
      ring
    refine Perm.ext fun z ↦ ?_
    simp only [spinPerm_apply, diskPerm_apply, diskRotation, rotation, hphase]
    exact if_congr (by rw [norm_encode_sq n hr.le]) rfl rfl

/-- The subgroup generated by two spin permutations about the standard left and right centres. -/
@[expose]
noncomputable def spinGroup (p : ℂ × ℂ) : Subgroup (Perm ℂ) :=
  Subgroup.closure {spinPerm leftCenter p.1, spinPerm rightCenter p.2}

/-- Negating the left spin parameter preserves the group. -/
@[simp]
theorem spinGroup_neg_left (u v : ℂ) : spinGroup (-u, v) = spinGroup (u, v) := by
  simp only [spinGroup, spinPerm_neg]

/-- Negating the right spin parameter preserves the group. -/
@[simp]
theorem spinGroup_neg_right (u v : ℂ) : spinGroup (u, -v) = spinGroup (u, v) := by
  simp only [spinGroup, spinPerm_neg]

/-- At encoded orders and nonnegative radii the spin group is the two-disk group. -/
theorem spinGroup_encode (n₁ n₂ : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    spinGroup (encode n₁ r₁, encode n₂ r₂) = GG n₁ n₂ r₁ r₂ := by
  rw [spinGroup, GG_eq_closure, permA, permB,
    spinPerm_encode leftCenter n₁ hr₁, spinPerm_encode rightCenter n₂ hr₂]

/-- When some radius gives an infinite group, the diagonal encoded family is infinite exactly
at and above the critical radius. -/
theorem infinite_spinGroup_encode_iff {n : ℕ} (hn : (infiniteRadii n).Nonempty) (r : ℝ) :
    Infinite (spinGroup (encode n r, encode n r)) ↔ criticalRadius n ≤ r := by
  have hencode : encode n r = encode n (max r 0) := by
    rcases le_total r 0 with hr | hr
    · simp [max_eq_right hr, encode, Real.sqrt_eq_zero_of_nonpos hr]
    · rw [max_eq_left hr]
  rw [hencode, spinGroup_encode n n (le_max_right _ _) (le_max_right _ _),
    ← mem_infiniteRadii, infiniteRadii_eq_Ici hn, Set.mem_Ici, le_max_iff]
  exact or_iff_left (not_le_of_gt (zero_lt_one.trans_le (one_le_criticalRadius hn)))

end TDCSG.Family

end
