/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ChordObserver
public import TDCSG.Walls.GoldenStep
public import TDCSG.Physics.Exterior
public import Mathlib.GroupTheory.Perm.Sign

/-!
# The fivefold reading on an exterior circle

A fixed active letter traces one circle. Its anchor histogram is the same in either direction.
The two distances used by the readout are the side and diagonal lengths in the physical and
internal fivefold label geometry.
-/

@[expose] public section

namespace TDCSG.Walls.ChordObserver

open Family Finset Five
open scoped goldenRatio

noncomputable section

/-- If the fixed exterior letter fires at the seed, every iteration remains active. -/
theorem exterior_iterate_fixed (n : ℕ) (l : Letter) {R : ℝ} {v : ℂ} (h : R < ‖v‖) (k : ℕ) :
    (Exterior.step n R l)^[k] (l.center + v) = l.center + l.factor n ^ k * v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have ha : R < dist (l.center + l.factor n ^ k * v) l.center := by
      simpa [dist_eq_norm, norm_pow, l.norm_factor] using h
    rw [Exterior.step, ite_eq_left ha]
    simp [Letter.glob, pow_succ', mul_assoc]

/-- The squared chord from the seed, divided by its squared radius. -/
def exteriorAnchorDistance (l : Letter) (R : ℝ) (v : ℂ) (j : Fin 5) : ℝ :=
  dist ((Exterior.step 5 R l)^[j.val] (l.center + v)) (l.center + v) ^ 2 / ‖v‖ ^ 2

/-- The squared chord histogram of the circle in cyclic order from an anchor. -/
def fiveAnchorDistance (j : Fin 5) : ℝ :=
  if j = 0 then 0 else if j = 1 ∨ j = 4 then 3 - φ else 2 + φ

private theorem sq_chord_eq_re {z : ℂ} (hz : ‖z‖ = 1) : ‖z - 1‖ ^ 2 = 2 - 2 * z.re := by
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, Complex.normSq_eq_norm_sq, hz]
  simp only [map_one, mul_one, one_pow, one_add_one_eq_two]

/-- The two opposite orientations give the same squared anchor distances on the fivefold orbit. -/
theorem exteriorAnchorDistance_eq (l : Letter) {R : ℝ} {v : ℂ}
    (hR : 0 ≤ R) (h : R < ‖v‖) (j : Fin 5) :
    exteriorAnchorDistance l R v j = fiveAnchorDistance j := by
  rw [exteriorAnchorDistance, exterior_iterate_fixed _ _ h, dist_eq_norm,
    show l.center + l.factor 5 ^ j.val * v - (l.center + v) = (l.factor 5 ^ j.val - 1) * v by ring,
    norm_mul, mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ (hR.trans_lt h).ne')]
  have hchord (k : ℕ) : ‖zeta ^ k - 1‖ ^ 2 = 2 - 2 * (zeta ^ k).re :=
    sq_chord_eq_re (by simp [norm_pow, norm_zeta])
  have hf (k : ℕ) : ‖(zeta ^ 4) ^ k - 1‖ ^ 2 = 2 - 2 * (zeta ^ (4 * k % 5)).re := by
    rw [← pow_mul, ← zeta_pow_mod (4 * k), hchord]
  cases l <;>
    fin_cases j <;>
    norm_num [fiveAnchorDistance, Letter.factor, exp_rotationAngle_five, exp_two_pi_I_div_five,
      hchord, hf, sq_chord_eq_re norm_zeta, re_zeta, re_zeta_sq, re_zeta_pow_three,
      re_zeta_pow_four] <;> ring

/-- The normalized disk Poisson kernel, in terms of squared chord distance. -/
def poisson (x D : ℝ) : ℝ := (1 - x ^ 2) / ((1 - x) ^ 2 + x * D)

/-- Averaging the folded weights over the single-anchor exterior histogram gives the
conductor-five numerator divided by its period denominator. -/
theorem exterior_poisson_five (l : Letter) {R x : ℝ} {v : ℂ}
    (hR : 0 ≤ R) (h : R < ‖v‖) (hx₀ : 0 < x) (hx₁ : x < 1) :
    (∑ j, (fiveWeight (exteriorAnchorDistance l R v j)).re *
      poisson x (exteriorAnchorDistance l R v j)) / 10 =
      (x - x ^ 2 - x ^ 3 + x ^ 4) / (1 - x ^ 5) := by
  let A := (1 - x) ^ 2 + x * (3 - φ)
  let B := (1 - x) ^ 2 + x * (2 + φ)
  have hs : 0 < A := add_pos_of_nonneg_of_pos (sq_nonneg _)
    (mul_pos hx₀ (by linarith [Real.goldenRatio_lt_two]))
  have hl : 0 < B := add_pos_of_nonneg_of_pos (sq_nonneg _)
    (mul_pos hx₀ (by linarith [Real.goldenRatio_pos]))
  have hp : 0 < 1 - x ^ 5 := sub_pos.mpr (pow_lt_one₀ hx₀.le hx₁ (by decide))
  have hwS : (3 - φ) * (3 - (3 - φ)) = 2 * φ - 1 := by
    linear_combination -Real.goldenRatio_sq
  have hwL : (2 + φ) * (3 - (2 + φ)) = -(2 * φ - 1) := by
    linear_combination -Real.goldenRatio_sq
  have hprod : A * B = 1 + x + x ^ 2 + x ^ 3 + x ^ 4 := by
    dsimp [A, B]
    linear_combination -x ^ 2 * Real.goldenRatio_sq
  have hdiff : B - A = x * (2 * φ - 1) := by dsimp [A, B]; ring
  have hsq : (2 * φ - 1) ^ 2 = 5 := by linear_combination 4 * Real.goldenRatio_sq
  simp only [exteriorAnchorDistance_eq l hR h, fiveWeight_eq, Complex.ofReal_re,
    Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change (0 * (3 - 0) * poisson x 0 +
    ((3 - φ) * (3 - (3 - φ)) * poisson x (3 - φ) +
    ((2 + φ) * (3 - (2 + φ)) * poisson x (2 + φ) +
    ((2 + φ) * (3 - (2 + φ)) * poisson x (2 + φ) +
    (3 - φ) * (3 - (3 - φ)) * poisson x (3 - φ))))) / 10 = _
  rw [hwS, hwL]
  change (0 * (3 - 0) * poisson x 0 +
    ((2 * φ - 1) * ((1 - x ^ 2) / A) +
    (-(2 * φ - 1) * ((1 - x ^ 2) / B) +
    (-(2 * φ - 1) * ((1 - x ^ 2) / B) +
    (2 * φ - 1) * ((1 - x ^ 2) / A))))) / 10 = _
  calc
    _ = ((2 * φ - 1) * ((1 - x ^ 2) * (B - A))) / (5 * (A * B)) := by
      field_simp [hs.ne', hl.ne']
      ring
    _ = x * (1 - x ^ 2) / (A * B) := by
      rw [hdiff]
      conv_lhs => enter [1]; rw [show (2 * φ - 1) * ((1 - x ^ 2) * (x * (2 * φ - 1))) =
        (2 * φ - 1) ^ 2 * (x * (1 - x ^ 2)) by ring, hsq]
      exact mul_div_mul_left _ _ (by norm_num)
    _ = _ := by
      rw [hprod]
      have hpos : 0 < 1 + x + x ^ 2 + x ^ 3 + x ^ 4 := by positivity
      field_simp [hpos.ne', hp.ne']
      ring

/-- The parity of the step-multiplied cyclic order, with zero for a repeated site. -/
def orbitStepSign {N : ℕ} (j : Fin N) : ℤ := by
  classical
  exact if hj : Function.Injective (fun i : Fin N ↦ j * i) then
    (Equiv.Perm.sign (Equiv.ofBijective _ ⟨hj, Finite.surjective_of_injective hj⟩) : ℤ)
  else 0

private theorem orbitStepSign_of_perm {N : ℕ} {j : Fin N} (e : Equiv.Perm (Fin N))
    (he : ∀ i, e i = j * i) : orbitStepSign j = (Equiv.Perm.sign e : ℤ) := by
  have hj : Function.Injective (fun i : Fin N ↦ j * i) :=
    fun i k h ↦ e.injective (by rwa [he i, he k])
  have heq : Equiv.ofBijective _ ⟨hj, Finite.surjective_of_injective hj⟩ = e :=
    Equiv.ext fun i ↦ (he i).symm
  simp only [orbitStepSign, dite_eq_left hj, heq]

private theorem orbitStepSign_five (j : Fin 5) :
    orbitStepSign j = if j = 0 then 0 else if j = 1 ∨ j = 4 then 1 else -1 := by
  classical
  fin_cases j
  · simp [orbitStepSign]
  · change orbitStepSign (1 : Fin 5) = _
    rw [orbitStepSign_of_perm (j := (1 : Fin 5)) 1 (by intro i; fin_cases i <;> decide)]
    simp
  · let e : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 4 3
    change orbitStepSign (2 : Fin 5) = _
    rw [orbitStepSign_of_perm (j := 2) e (by intro i; fin_cases i <;> decide)]
    norm_num [e, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap']
  · let e : Equiv.Perm (Fin 5) := Equiv.swap 1 3 * Equiv.swap 3 4 * Equiv.swap 4 2
    change orbitStepSign (3 : Fin 5) = _
    rw [orbitStepSign_of_perm (j := 3) e (by intro i; fin_cases i <;> decide)]
    norm_num [e, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap']
  · let e : Equiv.Perm (Fin 5) := Equiv.swap 1 4 * Equiv.swap 2 3
    change orbitStepSign (4 : Fin 5) = _
    rw [orbitStepSign_of_perm (j := 4) e (by intro i; fin_cases i <;> decide)]
    norm_num [e, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap']

/-- The distance weight at each orbit step equals the sign of that cyclic reordering,
scaled by the measured difference of the two nonzero squared chords. -/
theorem exteriorWeight_eq_signed_step (l : Letter) {R : ℝ} {v : ℂ}
    (hR : 0 ≤ R) (h : R < ‖v‖) (j : Fin 5) :
    (fiveWeight (exteriorAnchorDistance l R v j)).re =
      (2 * φ - 1) * (orbitStepSign j : ℝ) := by
  rw [exteriorAnchorDistance_eq l hR h, fiveWeight_eq, Complex.ofReal_re, orbitStepSign_five]
  by_cases h₀ : j = 0
  · simp [fiveAnchorDistance, h₀]
  by_cases h₁ : j = 1 ∨ j = 4
  · simp only [fiveAnchorDistance, h₀, h₁, ite_false, ite_true, Int.cast_one, mul_one]
    linear_combination -Real.goldenRatio_sq
  · simp only [fiveAnchorDistance, h₀, h₁, ite_false, Int.cast_neg, Int.cast_one]
    linear_combination -Real.goldenRatio_sq

/-- The first adjacent label difference has the physical side length and internal diagonal
length, the two squared distances in the fivefold observer. -/
theorem five_star_adjacent (i : Fin 5) :
    ‖Five.Label.proj (Five.Label.basis i - Five.Label.basis (i + 1))‖ ^ 2 = 3 - φ ∧
    ‖Five.Label.internal (Five.Label.basis i - Five.Label.basis (i + 1))‖ ^ 2 = 2 + φ := by
  have hs : ‖Five.Label.proj (Five.Label.basis i - Five.Label.basis (i + 1))‖ =
      Five.Label.shortChord := by
    simpa [Five.Label.goldenRoot] using Five.Label.norm_proj_goldenRoot 0 i
  have hl : ‖Five.Label.internal (Five.Label.basis i - Five.Label.basis (i + 1))‖ =
      Five.Label.longChord := by
    simpa [Five.Label.goldenRoot] using Five.Label.norm_internal_goldenRoot 0 i
  rw [hs, hl, Five.Label.shortChord_sq, Five.Label.longChord_sq]
  exact ⟨rfl, rfl⟩

end

end TDCSG.Walls.ChordObserver
