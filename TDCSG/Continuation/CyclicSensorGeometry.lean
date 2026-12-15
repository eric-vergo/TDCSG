/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.CyclicSensorTwoPower
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The circle readout

The directed register keeps the complex site on the exact circle. The reversal register
keeps the squared distance from the starting site.
-/

@[expose] public section

namespace TDCSG.Continuation.CyclicSensor

/-- The squared normalized chord from the starting site to the step labelled by `j`. -/
noncomputable def squaredChord {d : ℕ} [NeZero d] (j : ZMod d) : ℝ :=
  ‖(ZMod.toCircle j : ℂ) - 1‖ ^ 2

private theorem circle_chord_eq_re (z : Circle) :
    ‖(z : ℂ) - 1‖ ^ 2 = 2 - 2 * (z : ℂ).re := by
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, Circle.normSq_coe]
  simp only [map_one, mul_one, one_add_one_eq_two]

private theorem circle_eq_or_inv {z w : Circle} (h : (z : ℂ).re = (w : ℂ).re) :
    z = w ∨ z = w⁻¹ := by
  have hz := Circle.normSq_coe z
  have hw := Circle.normSq_coe w
  rw [Complex.normSq_apply] at hz hw
  have hprod : ((z : ℂ).im - (w : ℂ).im) * ((z : ℂ).im + (w : ℂ).im) = 0 := by
    rw [h] at hz
    nlinarith
  rcases mul_eq_zero.mp hprod with hi | hi
  · exact Or.inl (Subtype.ext (Complex.ext h (sub_eq_zero.mp hi)))
  · refine Or.inr (Subtype.ext (Complex.ext ?_ ?_)) <;> rw [Circle.coe_inv_eq_conj]
    · simpa using h
    · simpa using eq_neg_of_add_eq_zero_left hi

/-- Squared chords identify exactly the two step orientations on a positive-radius circle
after normalizing by the squared radius. -/
theorem squaredChord_eq_iff {d : ℕ} [NeZero d] {i j : ZMod d} :
    squaredChord i = squaredChord j ↔ i = j ∨ i = -j := by
  simp only [squaredChord, circle_chord_eq_re]
  constructor
  · intro h
    have hre : (ZMod.toCircle i : ℂ).re = (ZMod.toCircle j : ℂ).re := by linarith
    rcases circle_eq_or_inv hre with he | he
    · exact Or.inl (ZMod.injective_toCircle he)
    · exact Or.inr (ZMod.injective_toCircle
        (he.trans ((ZMod.toCircle (N := d)).map_neg_eq_inv j).symm))
  · rintro (rfl | rfl)
    · rfl
    · rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.conj_re]

/-- The physical squared chord gives precisely the quotient register's fibre relation. -/
theorem squaredChord_eq_iff_chord_class {d : ℕ} [NeZero d] (u v : (ZMod d)ˣ) :
    squaredChord (u : ZMod d) = squaredChord (v : ZMod d) ↔
      QuotientGroup.mk' (reversal d) u = QuotientGroup.mk' (reversal d) v := by
  rw [squaredChord_eq_iff, chord_class_eq_iff]
  simp only [← Units.val_inj, Units.val_neg]

/-- A stride changes the period of the circle to its level divided by the stride gcd. -/
theorem stride_period {d : ℕ} [NeZero d] (n : ℕ) :
    orderOf (ZMod.toCircle (n : ZMod d)) = d / d.gcd n := by
  have h := orderOf_injective (ZMod.toCircle (N := d)).toMonoidHom
    ZMod.injective_toCircle (Multiplicative.ofAdd (n : ZMod d))
  exact h.trans (ZMod.addOrderOf_coe n (NeZero.ne d))

/-- Rejecting early repeats on the original circle is exactly the unit gate at that level. -/
theorem stride_full_period_iff {d : ℕ} [NeZero d] (n : ℕ) :
    orderOf (ZMod.toCircle (n : ZMod d)) = d ↔ IsUnit (n : ZMod d) := by
  rw [stride_period, ZMod.isUnit_iff_coprime, Nat.coprime_comm]
  constructor
  · intro h
    have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_left d n)
    rw [h] at hmul
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne d))
    simpa only [Nat.mul_one] using hmul
  · intro h
    rw [h.gcd_eq_one, Nat.div_one]

end TDCSG.Continuation.CyclicSensor
