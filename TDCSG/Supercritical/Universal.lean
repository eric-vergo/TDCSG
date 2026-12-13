/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Family.UniversalLinear
public import TDCSG.Supercritical.FirstRadius
public import TDCSG.Supercritical.FiveExact

/-!
# Marked spin actions and thresholds in the universal representation

At a fixed center the image of the rightmost point determines the square of the spin
parameter. For a nonidentity turn this point also detects the radius of the moving disk.
The universal representation detects both infinitude thresholds by testing individual
basis vectors in an encoded slice.
-/

public section

open Complex Equiv Metric TDCSG.Family
open scoped Real goldenRatio

namespace TDCSG.Supercritical

variable {c u v : ℂ}

private theorem phase_sq_mul (u : ℂ) : phase u ^ 2 * (‖u‖ : ℂ) ^ 2 = u ^ 2 := by
  by_cases hu : u = 0
  · simp [hu]
  rw [← mul_pow, phase, ite_eq_right hu, div_mul_cancel₀ _ (ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr hu))]

private theorem rim_dist (c u : ℂ) : dist (c + (‖u‖ : ℂ) ^ 2) c = ‖u‖ ^ 2 := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_pow, Complex.norm_of_nonneg (norm_nonneg u)]

private theorem spinPerm_rim (c u : ℂ) :
    spinPerm c u (c + (‖u‖ : ℂ) ^ 2) = c + u ^ 2 := by
  rw [spinPerm_apply_of_mem (mem_closedBall.mpr (rim_dist c u).le), add_sub_cancel_left,
    phase_sq_mul]

/-- Exactly the real spin parameters give the identity permutation. -/
theorem spinPerm_eq_one_iff : spinPerm c u = 1 ↔ u.im = 0 := by
  by_cases hu : u = 0
  · simp [hu]
  have he : (‖u‖ : ℂ) ^ 2 = u * (starRingEnd ℂ) u := by
    rw [mul_conj, ← Complex.sq_norm, ofReal_pow]
  constructor
  · intro h
    have h₁ := spinPerm_rim c u
    rw [h, Perm.one_apply, he, pow_two u, add_right_inj] at h₁
    exact conj_eq_iff_im.mp (mul_left_cancel₀ hu h₁)
  · intro h
    have hphase : phase u ^ 2 = 1 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)))
      rw [phase_sq_mul, one_mul, he, conj_eq_iff_im.mpr h, pow_two]
    apply Perm.ext
    intro z
    simp [spinPerm_apply, hphase]

private theorem radius_le_of_spinPerm_eq (h : spinPerm c u = spinPerm c v)
    (hu : spinPerm c u ≠ 1) : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  by_contra! hlt
  have hz : c + (‖u‖ : ℂ) ^ 2 ∉ closedBall c (‖v‖ ^ 2) := by
    rwa [mem_closedBall, rim_dist, not_le]
  have he := spinPerm_rim c u
  rw [h, spinPerm_apply_of_notMem hz, add_right_inj] at he
  apply hu
  rw [spinPerm_eq_one_iff]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he.symm with hu' | hu'
  · rw [hu', ofReal_im]
  · rw [hu', neg_im, ofReal_im, neg_zero]

/-- A nonidentity disk permutation determines its spin parameter up to sign. -/
theorem spinPerm_eq_iff_of_ne_one (hu : spinPerm c u ≠ 1) :
    spinPerm c u = spinPerm c v ↔ u = v ∨ u = -v := by
  constructor
  · intro h
    have hv : spinPerm c v ≠ 1 := h ▸ hu
    have he := le_antisymm (radius_le_of_spinPerm_eq h hu) (radius_le_of_spinPerm_eq h.symm hv)
    have hnorm := (pow_left_inj₀ (norm_nonneg u) (norm_nonneg v) two_ne_zero).mp he
    have h₁ := spinPerm_rim c u
    rw [h, hnorm, spinPerm_rim, add_right_inj] at h₁
    exact sq_eq_sq_iff_eq_or_eq_neg.mp h₁.symm
  · rintro (rfl | rfl)
    · rfl
    · exact spinPerm_neg _ _

/-- The only additional coincidences occur when both turns are identities. -/
theorem spinPerm_eq_iff :
    spinPerm c u = spinPerm c v ↔ u = v ∨ u = -v ∨ (u.im = 0 ∧ v.im = 0) := by
  by_cases hu : spinPerm c u = 1
  · rw [hu, eq_comm, spinPerm_eq_one_iff]
    have h := spinPerm_eq_one_iff.mp hu
    refine ⟨fun hv ↦ .inr (.inr ⟨h, hv⟩), ?_⟩
    rintro (rfl | rfl | ⟨-, hv⟩)
    exacts [h, by simpa using h, hv]
  · rw [spinPerm_eq_iff_of_ne_one hu]
    simp [mt spinPerm_eq_one_iff.mpr hu]

/-- Equality of the ordered generators on two parameter slices, in the same coordinates. -/
theorem ordered_generators_eq_iff (p q : SpinPair) :
    (universalA p, universalB p) = (universalA q, universalB q) ↔
      (p.1 = q.1 ∨ p.1 = -q.1 ∨ (p.1.im = 0 ∧ q.1.im = 0)) ∧
      (p.2 = q.2 ∨ p.2 = -q.2 ∨ (p.2.im = 0 ∧ q.2.im = 0)) := by
  rw [Prod.mk.injEq]
  exact and_congr spinPerm_eq_iff spinPerm_eq_iff

variable {m n : ℕ} {r : ℝ}

/-- The first threshold detects an infinite-dimensional cyclic span at some seed. -/
theorem exists_infinite_cyclicSpan_iff (h : Admissible m n) (hr : 0 ≤ r) :
    (∃ z ∈ closedUnion r,
      ¬ FiniteDimensional ℂ (universalCyclicSpan (encode m r, encode n r) z)) ↔
      firstRadius m n ≤ r := by
  simp only [finiteDimensional_universalCyclicSpan_encode_iff m n hr hr]
  exact hasInfinite_iff_firstRadius_le h

/-- The supercritical threshold detects infinite-dimensional cyclic spans at every seed. -/
theorem all_infinite_cyclicSpan_iff (h : Admissible m n) (hr : 0 ≤ r) :
    (∀ z ∈ closedUnion r,
      ¬ FiniteDimensional ℂ (universalCyclicSpan (encode m r, encode n r) z)) ↔
      superRadius m n ≤ r := by
  simp only [finiteDimensional_universalCyclicSpan_encode_iff m n hr hr]
  rw [← allInfinite_closedUnion_iff h, AllInfinite]
  exact (and_iff_right (show (closedUnion r).Nonempty from
    ⟨leftCenter, Or.inl (mem_closedBall_self hr)⟩)).symm

/-- The two distinct thresholds for the encoded fivefold slice. -/
theorem five_cyclicSpan_thresholds (hr : 0 ≤ r) :
    ((∃ z ∈ closedUnion r,
      ¬ FiniteDimensional ℂ (universalCyclicSpan (encode 5 r, encode 5 r) z)) ↔
      √(3 + φ) ≤ r) ∧
    ((∀ z ∈ closedUnion r,
      ¬ FiniteDimensional ℂ (universalCyclicSpan (encode 5 r, encode 5 r) z)) ↔
      2 * √(4 - √5) ≤ r) := by
  rw [exists_infinite_cyclicSpan_iff five_admissible hr,
    all_infinite_cyclicSpan_iff five_admissible hr, firstRadius_eq_criticalRadius,
    CriticalRadius.criticalRadius_five, superRadius_five]
  exact ⟨Iff.rfl, Iff.rfl⟩

end TDCSG.Supercritical
