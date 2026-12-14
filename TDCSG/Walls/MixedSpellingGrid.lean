/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MixedSpellingMoves

/-!
# A two-direction lattice for mixed orders

A power from each disk has its real part in the middle half of the unit diameter.
Exchanging these powers supplies a nonzero vector of norm at most six.
-/

@[expose] public noncomputable section

open Complex Metric TDCSG.Physics.SpinMask TDCSG.Supercritical
open scoped Real ComplexConjugate

namespace TDCSG.Walls.MixedSpelling

variable {m n : ℕ} {s : ℝ} {x y : ℂ} {u w : Word}

/-- Choose an angle between 60 and 120 degrees without a common-order computation. -/
theorem middle_power (hm : 3 ≤ m) :
    ∃ i : ℤ, |(root m ^ i).re| ≤ 1 / 2 := by
  let k := (m + 5) / 6
  have h₁ : m ≤ 6 * k := by unfold k; omega
  have h₂ : 3 * k ≤ m := by unfold k; omega
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let a := 2 * π * k / m
  have hlo : π / 3 ≤ a := by
    apply (le_div_iff₀ hm').mpr
    have h : (m : ℝ) ≤ 6 * k := by exact_mod_cast h₁
    nlinarith [Real.pi_pos]
  have hhi : a ≤ π - π / 3 := by
    apply (div_le_iff₀ hm').mpr
    have h : 3 * (k : ℝ) ≤ m := by exact_mod_cast h₂
    nlinarith [Real.pi_pos]
  have lo := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos] : 0 ≤ a)
    (by linarith [Real.pi_pos] : π - π / 3 ≤ π) hhi
  have hi := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ π / 3)
    (by linarith [Real.pi_pos] : a ≤ π) hlo
  rw [Real.cos_pi_sub, Real.cos_pi_div_three] at lo
  rw [Real.cos_pi_div_three] at hi
  refine ⟨k, ?_⟩
  rw [zpow_natCast, root, ← exp_nat_mul,
    show (k : ℂ) * -(2 * π * I / m) = ((-a : ℝ) : ℂ) * I by unfold a; push_cast; ring,
    exp_ofReal_mul_I_re, Real.cos_neg]
  exact abs_le.mpr ⟨lo, hi⟩

/-- Translation directions with bounded length and a reduced angle. -/
structure Grid (m n : ℕ) where
  e : ℂ
  h : ℂ
  ne : e ≠ 0
  size : ‖e‖ ≤ 6
  unit : ‖h‖ = 1
  angle : |h.re| ≤ 1 / 2
  first : Move m n e
  second : Move m n (e * h)

private theorem chord_sq {z : ℂ} (hu : ‖z‖ = 1) (ha : |z.re| ≤ 1 / 2) :
    z ≠ 1 ∧ ‖1 - z‖ ^ 2 ≤ 3 := by
  constructor
  · intro hz; simp [hz] at ha; norm_num at ha
  rw [norm_sub_rev, ← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, hu]
  simp
  linarith [(abs_le.mp ha).1]

theorem grid_exists (hm : 3 ≤ m) (hn : 3 ≤ n) : Nonempty (Grid m n) := by
  obtain ⟨i, hi⟩ := middle_power hm
  obtain ⟨j, hj⟩ := middle_power hn
  have hu : ‖root m ^ i‖ = 1 := by simp [norm_zpow]
  obtain ⟨hne, hb⟩ := chord_sq hu hi
  obtain ⟨hne', hb'⟩ := chord_sq (by simp [norm_zpow]) hj
  refine ⟨⟨chord m n i j, root m ^ i, ?_, ?_, hu, hi, move_chord _ _ _ _,
    by rw [mul_comm]; exact move_rotated _ _ _ _ _⟩⟩
  · unfold chord
    exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne.symm))
      (sub_ne_zero.mpr hne'.symm)
  rw [chord, norm_mul, norm_mul]
  norm_num
  nlinarith [sq_nonneg (‖1 - root m ^ i‖ - ‖1 - root n ^ j‖)]

namespace Grid

variable (G : Grid m n)

/-- Real coordinates in units of the chosen commutator. -/
def vec (a b : ℝ) := G.e * (a + (b : ℂ) * G.h)

/-- Integer combinations of the two translations. -/
def Integral (x : ℂ) : Prop := ∃ i j : ℤ, x = G.vec i j

theorem coords (x : ℂ) : ∃ a b : ℝ, x = G.vec a b := by
  have h : G.h.re ^ 2 + G.h.im ^ 2 = 1 := by
    simpa [normSq_apply, G.unit, sq] using normSq_eq_norm_sq G.h
  have ne : G.h.im ≠ 0 := by
    intro hz
    rw [hz] at h
    obtain ⟨h₁, h₂⟩ := abs_le.mp G.angle
    nlinarith
  let z := x / G.e
  refine ⟨z.re - z.im / G.h.im * G.h.re, z.im / G.h.im, ?_⟩
  unfold vec
  rw [mul_comm G.e]
  apply (div_eq_iff G.ne).mp
  change z = _
  apply Complex.ext <;> simp [ne]

theorem vec_sq (a b : ℝ) :
    ‖G.vec a b‖ ^ 2 = ‖G.e‖ ^ 2 * (a ^ 2 + b ^ 2 + 2 * a * b * G.h.re) := by
  rw [vec, norm_mul, mul_pow, ← normSq_eq_norm_sq (a + (b : ℂ) * G.h), normSq_add,
    normSq_mul, normSq_eq_norm_sq G.h, G.unit]
  congr 1
  simp only [normSq_ofReal, one_pow, mul_one, map_mul, conj_ofReal, mul_re, ofReal_re,
    conj_re, ofReal_im, zero_mul, sub_zero]
  ring

theorem small {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) : ‖G.vec a b‖ ≤ 11 := by
  have ht : |2 * a * b * G.h.re| ≤ 2 * 1 * 1 * (1 / 2 : ℝ) := by
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    gcongr
    exact G.angle
  have h : ‖G.vec a b‖ ^ 2 ≤ 6 ^ 2 * 3 := by
    rw [G.vec_sq]
    have he : a ^ 2 + b ^ 2 + 2 * a * b * G.h.re ≤ 3 := by
      nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b, (abs_le.mp ht).2]
    exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) G.size 2) (by norm_num))
  nlinarith

end Grid

end TDCSG.Walls.MixedSpelling
