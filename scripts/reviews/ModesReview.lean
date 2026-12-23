/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Independent checks on graph gaps and recovery on the reflected register -/

namespace TDCSG.Physics.ModesReview

section Graph

open TorsionSigned TorsionGraph MixtureRecovery SingleRepeat

/-- Equal energy and opposite products. The degree-eighteen joint test ties, while
the two types of single repetition have opposite signs and unequal magnitudes. -/
theorem signed_controls :
    gap (double wiring columnEdge) Bool (weights 1 1 1) = -790272 ∧
    gap (double wiring rowEdge) Bool (weights 1 1 1) = 395136 ∧
    gap (double wiring columnEdge) Bool (weights 1 1 (-1)) = 790272 ∧
    gap jointWiring Bool (weights 1 1 1) = gap jointWiring Bool (weights 1 1 (-1)) := by
  norm_num [FixedEdge.double_eq, original_column, original_row, joint_gap, triple, energy,
    FixedEdge.pairs, weights]

/-- Both repetition coefficients are nonzero on the actual wiring. -/
theorem coefficients :
    graphCoefficient (double wiring columnEdge) Bool = 12348 ∧
    graphCoefficient (double wiring rowEdge) Bool = -6174 := by
  have h (j : DoublingTensor.Edge 2) :=
    gap_factor (double wiring j) Bool (weights 1 1 1) (total_weights ..)
      (by rw [Fintype.card_option, (DoublingTensor.sizes 2).2])
  have hc := h columnEdge
  have hr := h rowEdge
  rw [signed_controls.1] at hc
  rw [signed_controls.2.1] at hr
  norm_num [invariant, triple, energy, weights] at hc hr
  constructor <;> linarith

/-- The nonzero product assumption cannot be dropped even with unlimited graphs. -/
theorem missing_colour :
    ¬SameWeights (weights 1 0 1) (weights 2 0 1) ∧
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (g : E → V × V),
      gap g Bool (weights 1 0 1) = gap g Bool (weights 2 0 1) := by
  constructor
  · norm_num [sameWeights_iff, total, energy, weights]
  intro V E _ _ _ g
  rw [missing_gap _ _ _ (by simp [triple, weights]), missing_gap _ _ _ (by simp [triple, weights])]

private theorem no_root (a : ℚ) : a ^ 3 - 3 * a - 1 ≠ 0 := by
  intro h
  have hd : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have h₀ : a.num ^ 3 - 3 * a.num * (a.den : ℤ) ^ 2 - (a.den : ℤ) ^ 3 = 0 := by
    rw [← Rat.num_div_den a] at h
    field_simp at h
    have hq : (a.num : ℚ) ^ 3 - 3 * a.num * (a.den : ℚ) ^ 2 - (a.den : ℚ) ^ 3 = 0 := by
      linarith only [h]
    exact_mod_cast hq
  have h₂ := congrArg (fun n : ℤ ↦ (n : ZMod 2)) h₀
  push_cast at h₂
  have hf : ∀ x y : ZMod 2, x ^ 3 - 3 * x * y ^ 2 - y ^ 3 = 0 → x = 0 ∧ y = 0 := by
    decide
  obtain ⟨hn, hm⟩ := hf a.num a.den h₂
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨2, by decide, Int.natCast_dvd_natCast.mp
      (Int.dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn)),
      (ZMod.natCast_eq_zero_iff _ _).mp hm⟩) a.reduced

/-- The rational curve point at level six with coordinates (1, 9) has no rational
weight triple. The splitting test imposes a real restriction. -/
theorem nonsplit_point :
    (9 : ℚ) ^ 2 + 27 = 4 * (6 / 2) ^ 3 * 1 ^ 17 ∧
    ¬∃ w : Tetrahedron.Colour → ℚ,
      total w = 0 ∧ (triple w)⁻¹ = 1 ∧ invariant w = 6 := by
  refine ⟨by norm_num, ?_⟩
  rw [curve_x_iff_split 6 1 one_ne_zero]
  rintro ⟨a, b, c, ht, hp, hm⟩
  norm_num at hp hm
  apply no_root a
  linear_combination a ^ 2 * ht - a * hp + hm

end Graph

section Recovery

open Matrix MarkerRate MarkerTilt PairedLoss.Examples
open scoped Matrix ComplexConjugate

variable {Z : Type} [Fintype Z] [DecidableEq Z]
  (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
  (z : Bool → Z → ℂ) (hz : ∀ r, ∑ i, conj (z r i) * z r i = 1)

include ha hz in
/-- An attained zero, including the exceptional case when one route is absent. -/
theorem zero_attained_iff :
    0 ∈ errors a z ↔ (∃ r, a r = 0) ∨ overlap z = 0 := by
  have h : pMin a = 0 ↔ ∃ r, a r = 0 := by
    rcases le_total (‖a false‖ ^ 2) (‖a true‖ ^ 2) with he | he
    · rw [pMin, min_eq_left he]
      constructor
      · exact fun h ↦ ⟨false, by simpa using h⟩
      rintro ⟨r, hr⟩
      cases r
      · simp [hr]
      · exact le_antisymm (by simpa [hr] using he) (sq_nonneg _)
    · rw [pMin, min_eq_right he]
      constructor
      · exact fun h ↦ ⟨true, by simpa using h⟩
      rintro ⟨r, hr⟩
      cases r
      · exact le_antisymm (by simpa [hr] using he) (sq_nonneg _)
      · simp [hr]
  rw [← h]
  constructor
  · rintro ⟨A, hA, D, _, d, hd, he⟩
    have hlo := lower a ha z hz A hA d hd
    rw [← he] at hlo
    have h₀ := mul_nonneg (pMin_nonneg a) (sq_nonneg (overlap z))
    have heq : pMin a * overlap z ^ 2 = 0 := by linarith
    simpa using heq
  · intro he
    have hi := MarkerRate.upper_mem a ha z hz
    rcases he with h | h <;> simpa [h] using hi

include ha hz in
/-- The two-mode improvement and the signed-rank lower bound apply to the same
physical experiment, with a complete decoder and an isometric encoder. -/
theorem strict_sandwich (hpos : 0 < pMin a * overlap z ^ 2) :
    ∃ e ∈ errors a z, pMin a * overlap z ^ 2 / 14400 ≤ e ∧
      e < loss (pMin a * overlap z ^ 2) ∧ loss (pMin a * overlap z ^ 2) < 9 / 50 *
        (pMin a * overlap z ^ 2) := by
  obtain ⟨t, ht⟩ : ∃ t : Bool, ‖a (!t)‖ ^ 2 = pMin a := by
    rcases le_total (‖a false‖ ^ 2) (‖a true‖ ^ 2) with he | he
    · exact ⟨true, (min_eq_left he).symm⟩
    · exact ⟨false, (min_eq_right he).symm⟩
  have hq : guessError a z (ray (z t)) (guess t) = pMin a * overlap z ^ 2 := by
    have hh := miss_hit (z t) (hz t) t z hz
    rw [prob, hz, norm_one, one_pow, sub_self] at hh
    have hm := (miss_other (z t) t z).trans (cross_prob t z)
    cases t <;> simp only [Bool.not_true, Bool.not_false] at hm ht <;>
      simp [guessError, hh, hm, ht]
  have hhalf : pMin a ≤ 1 / 2 := by
    unfold pMin
    linarith [prob_sum a ha, min_le_left (‖a false‖ ^ 2) (‖a true‖ ^ 2),
      min_le_right (‖a false‖ ^ 2) (‖a true‖ ^ 2)]
  have hq' : pMin a * overlap z ^ 2 < 1 := by
    have hm := mul_le_mul_of_nonneg_left (overlap_sq_le z hz) (pMin_nonneg a)
    linarith
  have hw := ray_frame (z t) (hz t)
  have hd := guess_complete hw (guess t)
  obtain ⟨b, c, hA, hi⟩ :=
    both_improve hw (guess t) a ha z hz (hq.symm ▸ hpos) (hq.symm ▸ hq')
  refine ⟨_, ⟨_, hA, _, inferInstance, _, hd, rfl⟩,
    lower a ha z hz _ hA _ hd, ?_, loss_lt _ hpos⟩
  exact hi.trans_eq (congrArg loss hq)

/-- An imaginary overlap and unequal priors give an attained strict improvement
above a positive lower bound. -/
theorem imaginary_overlap :
    let p : Bool → ℂ := fun r ↦ if r then 4 / 5 else 3 / 5
    let v : Bool → Bool → ℂ := fun r i ↦
      if r then (if i then 0 else 1) else (if i then 4 / 5 else 3 * Complex.I / 5)
    ∃ e ∈ errors p v, 9 / 1000000 ≤ e ∧ e < loss (81 / 625) := by
  intro p v
  have hp : ∑ r, p r * conj (p r) = 1 := by
    simp only [Fintype.sum_bool, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_add]
    norm_num [p, norm_div]
  have hv : ∀ r, ∑ i, conj (v r i) * v r i = 1 := by
    intro r
    simp only [Fintype.sum_bool, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_add]
    cases r <;> norm_num [v, norm_mul, norm_div]
  have hq : pMin p * overlap v ^ 2 = 81 / 625 := by
    norm_num [pMin, p, overlap, v, norm_div, norm_mul, Complex.conj_I, min_def]
  obtain ⟨e, he, hlo, hi, _⟩ := strict_sandwich p hp v hv (by rw [hq]; norm_num)
  rw [hq] at hlo hi
  exact ⟨e, he, by linarith, hi⟩

/-- A single active route admits zero error even with identical markers. -/
theorem absent_route :
    0 ∈ errors (fun r ↦ if r then 1 else 0) (fun _ _ ↦ 1 : Bool → Unit → ℂ) := by
  apply (zero_attained_iff _ (by simp) _ (by simp)).mpr
  exact Or.inl ⟨false, rfl⟩

end Recovery

end TDCSG.Physics.ModesReview

open TDCSG.Physics
#print axioms SingleRepeat.separates_weights_iff
#print axioms SingleRepeat.distinct_gap_eq
#print axioms SingleRepeat.sameWeights_of_separated
#print axioms SingleRepeat.scaled_collision_iff_factorization_modEq
#print axioms SingleRepeat.primitive_representation
#print axioms SingleRepeat.curve_point
#print axioms SingleRepeat.sameWeights_iff_curve_x
#print axioms SingleRepeat.curve_rhs_no_common_root
#print axioms MarkerRate.bounds
#print axioms MarkerRate.zero_iff
#print axioms MarkerTilt.singleMode_optimal
#print axioms MarkerTilt.upper_mem
#print axioms ModesReview.signed_controls
#print axioms ModesReview.coefficients
#print axioms ModesReview.missing_colour
#print axioms ModesReview.nonsplit_point
#print axioms ModesReview.zero_attained_iff
#print axioms ModesReview.strict_sandwich
#print axioms ModesReview.imaginary_overlap
#print axioms ModesReview.absent_route
