/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SpinOddsBranch

/-!
# The marked chord observer on a literal exterior orbit

Compare twice the angle with the original angle. At order five the resulting
table is the primitive quadratic character. The spin word and chord formulas
use the same measured odds, before taking the trace of the spin observable.
-/

@[expose] public section

open TDCSG.Continuation.ThermalCover ZMod Finset
open scoped ComplexConjugate

namespace TDCSG.Exterior.SpinOdds

noncomputable section

variable {N : ℕ} [NeZero N] {R r : ℝ} {e x : ℂ} {l : Letter}

/-- Squared chord length divided by the squared radius. -/
def chord (j : ZMod N) : ℂ := 2 - stdAddChar j - stdAddChar (-j)

theorem Positive.square (hl : Positive l) (k : ℕ) :
    (half N l ^ k) ^ 2 = stdAddChar (k : ZMod N) := by
  rw [half, hl.angle, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    stdAddChar_apply, toCircle_natCast]
  push_cast
  congr 1
  ring

/-- The first site is on the marking ray. The comparison uses only distances
on the physical circle, without a sign or phase observation. -/
theorem chord_run (hl : Positive l) (he : ‖e‖ = 1) (hR : 0 ≤ R) (hr : R < r) (k : ℕ) :
    let z := point l.center e r 1
    ((dist (run N R (List.replicate k l) z) z / r : ℝ) : ℂ) ^ 2 = chord (k : ZMod N) := by
  have h₀ := hR.trans_lt hr
  have hd : dist (run N R (List.replicate k l) (point l.center e r 1))
      (point l.center e r 1) / r = ‖stdAddChar (k : ZMod N) - 1‖ := by
    rw [(repeat_step N l he norm_one hR hr k).2.1, dist_eq_norm, point, point,
      mul_one, hl.square, one_pow, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, norm_mul,
      he, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h₀]
    field_simp
  have hc : conj (stdAddChar (k : ZMod N)) = stdAddChar (-(k : ZMod N)) := by
    apply mul_left_cancel₀ (norm_ne_zero_iff.mp ((norm_phase (k : ZMod N)).symm ▸ one_ne_zero))
    rw [Complex.mul_conj', norm_phase, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one]
    simp
  dsimp only
  rw [hd, ← Complex.mul_conj', map_sub, map_one, hc, chord]
  linear_combination (phase_pair (k : ZMod N) k).mpr rfl

/-- Repeated classes count with multiplicity, including at orders below five. -/
def row (n : ZMod N) : ℂ := (if n = 1 then 1 else 0) + (if n = -1 then 1 else 0) -
    (if n = 2 then 1 else 0) - (if n = -2 then 1 else 0)

/-- Difference between the squared chords at twice and once the angle. -/
def weight (j : ZMod N) : ℂ := chord j * (3 - chord j)

theorem weight_neg (j : ZMod N) : weight (-j) = weight j := by
  rw [weight, weight, chord, chord, neg_neg]
  ring

theorem weight_eq (j : ZMod N) :
    weight j = stdAddChar j + stdAddChar (-j) - stdAddChar (2 * j) - stdAddChar (-2 * j) := by
  rw [weight, chord, neg_mul, two_mul j, neg_add, AddChar.map_add_eq_mul,
    AddChar.map_add_eq_mul]
  linear_combination -2 * (phase_pair j j).mpr rfl

theorem residue_row (j : ZMod N) :
    residue row j = (N : ℂ)⁻¹ * weight j := by
  rw [residue, invDFT_apply, smul_eq_mul, weight_eq]
  simp [row, smul_eq_mul, mul_add, mul_sub, mul_ite, sum_add_distrib, sum_sub_distrib]

/-- The rational Poisson observer as a function of the normalized squared chord. -/
def poisson (x d : ℂ) : ℂ := (1 - x ^ 2) / ((1 - x) ^ 2 + x * d)

theorem poisson_eq (j : ZMod N) (hx : ‖x‖ < 1) :
    poisson x (chord j) = 1 + bose (stdAddChar j) x + bose (stdAddChar (-j)) x := by
  have ha := sub_ne_zero.mpr (regular (norm_phase j) hx).symm
  have hb := sub_ne_zero.mpr (regular (norm_phase (-j)) hx).symm
  have hp := (phase_pair j j).mpr rfl
  have he : (1 - x) ^ 2 + x * chord j =
      (1 - stdAddChar j * x) * (1 - stdAddChar (-j) * x) := by
    rw [chord]
    linear_combination -x ^ 2 * hp
  rw [poisson, he, bose, bose]
  rw [div_eq_iff (mul_ne_zero ha hb), add_mul, add_mul, one_mul,
    ← mul_assoc (_ / _) (1 - stdAddChar j * x), div_mul_cancel₀ _ ha,
    mul_comm (1 - stdAddChar j * x) (1 - stdAddChar (-j) * x),
    ← mul_assoc (_ / _) (1 - stdAddChar (-j) * x), div_mul_cancel₀ _ hb]
  linear_combination x ^ 2 * hp

theorem weight_sum (hn : 2 < N) : ∑ j : ZMod N, weight j = 0 := by
  have h₁ : (1 : ZMod N) ≠ 0 := by
    simpa using (natCast_eq_zero_iff 1 N).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h₂ : (2 : ZMod N) ≠ 0 := by
    simpa using (natCast_eq_zero_iff 2 N).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hn)
  have he := residue_inversion (row (N := N)) 0
  simp only [residue_row, pow_zero, mul_one, ← mul_sum, Nat.cast_zero] at he
  have hz : row (0 : ZMod N) = 0 := by
    simp [row, h₁.symm, h₂.symm, (neg_ne_zero.mpr h₁).symm, (neg_ne_zero.mpr h₂).symm]
  rw [hz] at he
  exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N)))

/-- The chord statistic and the lifted-branch synthesis agree at the original
odds argument, for every order at least three. -/
theorem chord_kernel (hn : 2 < N) (hx : ‖x‖ < 1) :
    (∑ j : ZMod N, weight j * poisson x (chord j)) / (2 * N) = kernel (row (N := N)) x := by
  have he : ∑ j : ZMod N, weight j * bose (stdAddChar j) x =
      ∑ j : ZMod N, weight j * bose (stdAddChar (-j)) x :=
    Fintype.sum_equiv (Equiv.neg _) _ _ fun j ↦ by simp [weight_neg]
  simp only [poisson_eq _ hx, mul_add, mul_one, sum_add_distrib, weight_sum hn, zero_add, he,
    kernel, residue_row, mul_assoc, ← mul_sum]
  ring

/-- The marked chord row at five, as a multiplicative character. -/
def five : DirichletCharacter ℂ 5 where
  toFun := row
  map_one' := by norm_num +decide [row]
  map_mul' a b := by
    let f (n : ZMod 5) : ℤ := (if n = 1 then 1 else 0) + (if n = -1 then 1 else 0) -
      (if n = 2 then 1 else 0) - (if n = -2 then 1 else 0)
    have hf (n : ZMod 5) : row n = f n := by simp [f, row, Int.cast_ite]
    have hm : ∀ a b : ZMod 5, f (a * b) = f a * f b := by unfold f; decide
    rw [hf, hf, hf, hm, Int.cast_mul]
  map_nonunit' a ha := by
    have h := (show ∀ a : ZMod 5, ¬IsUnit a → a = 0 by decide) a ha
    subst a
    norm_num +decide [row]

theorem five_two : five 2 = -1 := by
  change row (2 : ZMod 5) = _
  norm_num +decide [row]

theorem five_primitive : five.IsPrimitive := by
  have h : five ≠ 1 := by
    intro he
    have hh := five_two
    rw [he, MulChar.one_apply (show IsUnit (2 : ZMod 5) by decide)] at hh
    norm_num at hh
  exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp five.conductor_dvd_level).resolve_left
    (mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)

/-- Among these marked rows, the normalization and the single multiplication
test at two already detect order five. -/
theorem detects_five (hn : 2 < N) :
    row (1 : ZMod N) = 1 ∧ row (2 * 2 : ZMod N) = row (2 : ZMod N) ^ 2 ↔ N = 5 := by
  constructor
  · rintro ⟨h₁, h₂⟩
    by_contra h
    rcases show N = 3 ∨ N = 4 ∨ 5 < N by omega with rfl | rfl | hN
    · norm_num +decide [row] at h₁
    · norm_num +decide [row] at h₂
    have ne (k : ℕ) (hk : 0 < k) (h' : k ≤ 5) : (k : ZMod N) ≠ 0 :=
      (natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
    have h₃ : (2 : ZMod N) ≠ 1 := fun he ↦ ne 1 (by decide) (by decide)
      (by push_cast; linear_combination he)
    have h₄ : (2 : ZMod N) ≠ -1 := fun he ↦ ne 3 (by decide) (by decide)
      (by push_cast; linear_combination he)
    have h₅ : (2 : ZMod N) ≠ -2 := fun he ↦ ne 4 (by decide) (by decide)
      (by push_cast; linear_combination he)
    have h₆ : (2 * 2 : ZMod N) ≠ 1 := fun he ↦ ne 3 (by decide) (by decide)
      (by push_cast; linear_combination he)
    have h₇ : (2 * 2 : ZMod N) ≠ -1 := fun he ↦ ne 5 (by decide) (by decide)
      (by push_cast; linear_combination he)
    rw [row, row, ite_eq_right h₃, ite_eq_right h₄, ite_eq_right h₅,
      ite_eq_right h₆, ite_eq_right h₇, ite_eq_left (rfl : (2 : ZMod N) = 2)] at h₂
    split_ifs at h₂ <;> norm_num at h₂
  · rintro rfl
    exact ⟨map_one five, (map_mul five 2 2).trans (sq _).symm⟩

theorem five_slots (hx : ‖x‖ < 1) (S : Set (ZMod 10)) :
    Reads five x ((fun j ↦ -stdAddChar j) '' S) ↔ 1 ∈ S ∧ 3 ∈ S ∧ 7 ∈ S ∧ 9 ∈ S := by
  rw [reads_primitive five_primitive ⟨2, rfl⟩ hx]
  constructor
  · exact fun h ↦ ⟨h 1 (by decide), h 3 (by decide), h 7 (by decide), h 9 (by decide)⟩
  · rintro ⟨h₁, h₃, h₇, h₉⟩ j hj
    have := (show ∀ a : ZMod 10, IsUnit a → a = 1 ∨ a = 3 ∨ a = 7 ∨ a = 9 by decide) j hj
    rcases this with rfl | rfl | rfl | rfl <;> assumption

/-- Averaging the two sheets negates the fivefold chord readout at squared odds. -/
theorem five_trace (hx : ‖x‖ < 1) :
    (kernel five x + kernel five (-x)) / 2 =
      -((∑ j : ZMod 5, weight j * poisson (x ^ 2) (chord j)) / 10) := by
  have hx' : ‖x ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx two_ne_zero
  rw [trace_character _ hx, five_two, neg_one_mul, show (five : ZMod 5 → ℂ) = row from rfl,
    ← chord_kernel (N := 5) (by decide) hx']
  norm_num

end

end TDCSG.Exterior.SpinOdds
