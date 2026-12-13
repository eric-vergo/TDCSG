/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Five
public import TDCSG.Family.Spin
public import TDCSG.Finiteness

/-!
# Hopf coordinates for spin pairs

A pair of complex spin parameters determines Pauli coordinates of its Hermitian outer
product. The time coordinate is the sum of the normalized disk radii, and the spatial
coordinates satisfy the null-cone identity. The coordinates identify spin pairs up to a common
unit phase. The two rotation multipliers can still depend on that phase, and at the same Hopf
coordinates the generated two-disk groups can have different finiteness.
-/

@[expose] public section

open Complex
open scoped ComplexConjugate

namespace TDCSG.Family

/-- Pauli coordinates with the two transverse real coordinates stored as one complex number. -/
@[ext]
structure HopfCoordinates where
  /-- The trace of the Hermitian outer product. -/
  t : ℝ
  /-- The difference of the two diagonal entries. -/
  z : ℝ
  /-- Twice the upper-right entry, with real part `x` and imaginary part `y`. -/
  xy : ℂ

/-- The real transverse coordinate. -/
def HopfCoordinates.x (h : HopfCoordinates) : ℝ :=
  h.xy.re

/-- The imaginary transverse coordinate. -/
def HopfCoordinates.y (h : HopfCoordinates) : ℝ :=
  h.xy.im

/-- The Pauli coordinates of the Hermitian outer product of a spin pair. -/
noncomputable def hopf (p : ℂ × ℂ) : HopfCoordinates :=
  ⟨‖p.1‖ ^ 2 + ‖p.2‖ ^ 2, ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2, 2 * p.1 * conj p.2⟩

/-- The time coordinate is the Euclidean length of the spatial coordinates on the future null
cone, expressed as a squared identity. -/
theorem hopf_null (p : ℂ × ℂ) :
    (hopf p).t ^ 2 = (hopf p).x ^ 2 + (hopf p).y ^ 2 + (hopf p).z ^ 2 := by
  have hxy : (hopf p).x ^ 2 + (hopf p).y ^ 2 = (2 * ‖p.1‖ * ‖p.2‖) ^ 2 := calc
    _ = normSq (hopf p).xy := by simp [HopfCoordinates.x, HopfCoordinates.y, normSq_apply, pow_two]
    _ = _ := by simp [normSq_eq_norm_sq, hopf]
  rw [hxy]
  simp only [hopf]
  ring

/-- The time coordinate is nonnegative. -/
theorem hopf_t_nonneg (p : ℂ × ℂ) : 0 ≤ (hopf p).t :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The time and vertical coordinates recover the left normalized radius. -/
theorem hopf_radius_left (p : ℂ × ℂ) : ((hopf p).t + (hopf p).z) / 2 = ‖p.1‖ ^ 2 := by
  simp only [hopf]
  ring

/-- The time and vertical coordinates recover the right normalized radius. -/
theorem hopf_radius_right (p : ℂ × ℂ) : ((hopf p).t - (hopf p).z) / 2 = ‖p.2‖ ^ 2 := by
  simp only [hopf]
  ring

/-- A common unit phase preserves all Hopf coordinates. -/
theorem hopf_unit_mul (p : ℂ × ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    hopf (u * p.1, u * p.2) = hopf p := by
  have hconj : u * conj u = 1 := by
    rw [Complex.mul_conj', hu]
    norm_num
  apply HopfCoordinates.ext
  · simp [hopf, hu]
  · simp [hopf, hu]
  change 2 * (u * p.1) * conj (u * p.2) = 2 * p.1 * conj p.2
  rw [map_mul]
  calc
    _ = (u * conj u) * (2 * p.1 * conj p.2) := by ring
    _ = _ := by rw [hconj, one_mul]

/-- Two spin pairs have the same Hopf coordinates exactly when they differ by a common unit
phase, including the zero pair. -/
theorem hopf_eq_iff_exists_unit_mul {p q : ℂ × ℂ} :
    hopf p = hopf q ↔ ∃ u : ℂ, ‖u‖ = 1 ∧ q = (u * p.1, u * p.2) := by
  constructor
  · intro h
    have h₁ : ‖p.1‖ = ‖q.1‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [← hopf_radius_left p, ← hopf_radius_left q, h]
    have h₂ : ‖p.2‖ = ‖q.2‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [← hopf_radius_right p, ← hopf_radius_right q, h]
    by_cases hp₁ : p.1 = 0
    · have hq₁ : q.1 = 0 := norm_eq_zero.mp (by simpa [hp₁] using h₁.symm)
      by_cases hp₂ : p.2 = 0
      · have hq₂ : q.2 = 0 := norm_eq_zero.mp (by simpa [hp₂] using h₂.symm)
        exact ⟨1, norm_one, Prod.ext (by simp [hp₁, hq₁]) (by simp [hp₂, hq₂])⟩
      · refine ⟨q.2 / p.2, ?_, Prod.ext ?_ (div_mul_cancel₀ _ hp₂).symm⟩
        · rw [norm_div, ← h₂, div_self (norm_ne_zero_iff.mpr hp₂)]
        · simp [hp₁, hq₁]
    · let u := q.1 / p.1
      have hu : ‖u‖ = 1 := by
        change ‖q.1 / p.1‖ = 1
        rw [norm_div, ← h₁, div_self (norm_ne_zero_iff.mpr hp₁)]
      have hfirst : q.1 = u * p.1 := (div_mul_cancel₀ _ hp₁).symm
      have hq₁ : q.1 ≠ 0 := norm_ne_zero_iff.mp (h₁ ▸ norm_ne_zero_iff.mpr hp₁)
      have hxy := congrArg HopfCoordinates.xy ((hopf_unit_mul p hu).trans h)
      change 2 * (u * p.1) * conj (u * p.2) = 2 * q.1 * conj q.2 at hxy
      rw [← hfirst] at hxy
      have hconj : conj (u * p.2) = conj q.2 :=
        mul_left_cancel₀ (mul_ne_zero (by norm_num) hq₁) hxy
      exact ⟨u, hu, Prod.ext hfirst (by simpa using congrArg conj hconj.symm)⟩
  · rintro ⟨u, hu, rfl⟩
    exact (hopf_unit_mul p hu).symm

/-- Changing the sign of the left parameter negates the transverse Hopf coordinates. -/
theorem hopf_neg_left (u v : ℂ) :
    hopf (-u, v) = { hopf (u, v) with xy := -(hopf (u, v)).xy } := by
  simp [hopf]

/-- Changing the sign of the right parameter negates the transverse Hopf coordinates. -/
theorem hopf_neg_right (u v : ℂ) :
    hopf (u, -v) = { hopf (u, v) with xy := -(hopf (u, v)).xy } := by
  simp [hopf]

/-- The diagonal encoding at a nonnegative radius has coordinates independent of the order. -/
theorem hopf_encode_diagonal (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    hopf (encode n r, encode n r) = ⟨2 * r, 0, 2 * (r : ℂ)⟩ := by
  apply HopfCoordinates.ext
  · simp [hopf, norm_encode_sq n hr, two_mul]
  · simp [hopf, norm_encode_sq n hr]
  change 2 * encode n r * conj (encode n r) = 2 * (r : ℂ)
  rw [mul_assoc, Complex.mul_conj', ← ofReal_pow, norm_encode_sq n hr]

/-- The diagonal spin group is infinite exactly when the order admits an infinite group and the
radius is at or above its critical radius. -/
theorem infinite_spinGroup_encode_iff_nonempty_and_le (n : ℕ) (r : ℝ) :
    Infinite (spinGroup (encode n r, encode n r)) ↔
      (infiniteRadii n).Nonempty ∧ criticalRadius n ≤ r := by
  constructor
  · intro h
    have hn : (infiniteRadii n).Nonempty := by
      by_cases hr : 0 ≤ r
      · rw [spinGroup_encode n n hr hr] at h
        exact ⟨r, h⟩
      · have hzero : encode n r = 0 := by
          simp [encode, Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hr)]
        have hbot : spinGroup (encode n r, encode n r) = ⊥ := by
          simp only [hzero, spinGroup, spinPerm_zero, Set.pair_eq_singleton,
            Subgroup.closure_singleton_one]
        rw [hbot] at h
        exact (not_finite_iff_infinite.2 h (by infer_instance)).elim
    exact ⟨hn, (infinite_spinGroup_encode_iff hn r).1 h⟩
  · rintro ⟨hn, hr⟩
    exact (infinite_spinGroup_encode_iff hn r).2 hr

/-- The diagonal spin group is finite exactly when its order admits no infinite group or its
radius is strictly below the critical radius. -/
theorem finite_spinGroup_encode_iff (n : ℕ) (r : ℝ) :
    Finite (spinGroup (encode n r, encode n r)) ↔
      ¬ (infiniteRadii n).Nonempty ∨ r < criticalRadius n := by
  rw [← not_infinite_iff_finite, infinite_spinGroup_encode_iff_nonempty_and_le,
    not_and_or, not_le]

/-- The order-one encoding is the negative square root of the radius. -/
theorem encode_one (r : ℝ) : encode 1 r = -(Real.sqrt r : ℂ) := by
  simp [encode, Complex.exp_neg_pi_mul_I]

/-- The order-one spin group is trivial at every radius. -/
theorem spinGroup_encode_one (r : ℝ) : spinGroup (encode 1 r, encode 1 r) = ⊥ := by
  rw [encode_one, spinGroup_neg_left, spinGroup_neg_right]
  have hphase : phase (Real.sqrt r : ℂ) = 1 := by
    by_cases hs : (Real.sqrt r : ℂ) = 0
    · simp [phase, hs]
    · rw [phase, ite_eq_right hs, Complex.norm_of_nonneg (Real.sqrt_nonneg r), div_self hs]
  have hperm (c : ℂ) : spinPerm c (Real.sqrt r : ℂ) = 1 := by
    classical
    exact Equiv.Perm.ext fun z ↦ by simp [spinPerm_apply, hphase]
  simp only [spinGroup, hperm, Set.pair_eq_singleton, Subgroup.closure_singleton_one]

private theorem infiniteRadii_five_nonempty : (infiniteRadii 5).Nonempty :=
  ⟨_, CriticalRadius.infinite_GG_five le_rfl⟩

/-- At the positive fivefold critical radius the order-one and order-five encodings have the
same Hopf coordinates, with a trivial group and an infinite group respectively. -/
theorem hopf_encode_one_five_at_criticalRadius :
    let r := criticalRadius 5
    0 < r ∧
      hopf (encode 1 r, encode 1 r) = hopf (encode 5 r, encode 5 r) ∧
      spinGroup (encode 1 r, encode 1 r) = ⊥ ∧
      Infinite (spinGroup (encode 5 r, encode 5 r)) := by
  dsimp only
  have hr : 0 < criticalRadius 5 :=
    zero_lt_one.trans_le (one_le_criticalRadius infiniteRadii_five_nonempty)
  exact ⟨hr, (hopf_encode_diagonal 1 hr.le).trans (hopf_encode_diagonal 5 hr.le).symm,
    spinGroup_encode_one _,
    (infinite_spinGroup_encode_iff infiniteRadii_five_nonempty _).2 le_rfl⟩

/-- At the fivefold critical radius the quarter-turn and fifth-turn encodings have the same
Hopf coordinates, with a finite group and an infinite group respectively. -/
theorem hopf_encode_four_five_at_criticalRadius :
    let r := criticalRadius 5
    hopf (encode 4 r, encode 4 r) = hopf (encode 5 r, encode 5 r) ∧
      Finite (spinGroup (encode 4 r, encode 4 r)) ∧
      Infinite (spinGroup (encode 5 r, encode 5 r)) := by
  dsimp only
  obtain ⟨hr, _, _, hfive⟩ := hopf_encode_one_five_at_criticalRadius
  refine ⟨(hopf_encode_diagonal 4 hr.le).trans (hopf_encode_diagonal 5 hr.le).symm, ?_, hfive⟩
  rw [spinGroup_encode 4 4 hr.le hr.le]
  exact finite_GG (by decide) _ _

end TDCSG.Family

end
