/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-!
# Collinear tests for three translations

On the real line the uniform quadratic criterion detects irrationality.
Even at an irrational spacing, the exponent for a fixed strict mask can fail
uniformly as a third tap vanishes.
-/

namespace TDCSG.Walls.TriangleUniformReview

open TriangleFilter TriangleUniform

theorem real_address (r : ℝ) : Function.Injective (address 1 r) ↔ Irrational r := by
  constructor
  · intro h
    rintro ⟨a, rfl⟩
    have hd : (a.den : ℂ) ≠ 0 := by exact_mod_cast a.den_ne_zero
    have he : address 1 ((a : ℝ) : ℂ) (a.num, 0) = address 1 ((a : ℝ) : ℂ) (0, a.den) := by
      simp only [address, zsmul_eq_mul, Int.cast_zero, zero_mul, add_zero, zero_add, mul_one,
        Int.cast_natCast, Rat.cast_def, Complex.ofReal_div, Complex.ofReal_intCast,
        Complex.ofReal_natCast]
      field_simp
    have hz : (0 : ℤ) = a.den := congrArg Prod.snd (h he)
    exact a.den_ne_zero (by omega)
  intro hr i j h
  have he := congrArg Complex.re h
  simp [address, zsmul_eq_mul] at he
  have hs : i.2 = j.2 := by
    by_contra hn
    apply (hr.intCast_mul (sub_ne_zero.mpr hn)).ne_int (j.1 - i.1)
    push_cast
    linarith
  rw [hs] at he
  exact Prod.ext (Int.cast_injective (add_right_cancel he)) hs

theorem real_criterion (r : ℝ) :
    (∃ K : ℝ, 0 < K ∧ StrictQuadratic 1 r K) ↔ Irrational r :=
  (strict_quadratic_iff ..).trans (real_address r)

/-- A lower bound on total magnitude keeps the scale of the residual meaningful. -/
def Trial (q : ℂ) (m d : ℕ) (K : ℝ) : Prop :=
  ∀ u v w : ℂ, ‖u‖ < ‖v‖ + ‖w‖ → ‖v‖ < ‖u‖ + ‖w‖ → ‖w‖ < ‖u‖ + ‖v‖ →
    1 ≤ ‖u‖ + ‖v‖ + ‖w‖ → Power 1 q u v w m d K

/-- The third tap has size 1/N. Its shift can be chosen arbitrarily. -/
theorem small_tap (q : ℂ) {m d : ℕ} (h : m < 2 * d) {K : ℝ} (hk : 0 < K) :
    ¬ Trial q m d K := by
  intro ht
  obtain ⟨N, hn⟩ := exists_nat_gt (K * 3 ^ m)
  have hp : 0 < (N : ℝ) := lt_trans (by positivity) hn
  have hN : 1 ≤ N := by exact_mod_cast hp
  have hw : ‖(1 / (N : ℂ))‖ = 1 / (N : ℝ) := by simp
  have h₁ : 1 / (N : ℝ) ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hN)
  have h₂ := one_div_pos.mpr hp
  have H : Power 1 q 1 (-1) (1 / N) m d K :=
    ht 1 (-1) (1 / N) (by rw [hw, norm_neg, norm_one]; linarith)
      (by rw [hw, norm_neg, norm_one]; linarith) (by rw [hw, norm_neg, norm_one]; linarith)
      (by rw [hw, norm_neg, norm_one]; linarith)
  obtain ⟨f, _, hf, hm, hx, hb, he⟩ := MaskPower.box_signal 1 N hN
  let D := 3 * (N : ℝ) ^ 2
  have hd : 0 < D := by unfold D; positivity
  let g := fun z ↦ f z / (D : ℂ)
  have hg : (∑' z, ‖g z‖) ≤ 1 := by
    simp only [g, norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le, tsum_div_const]
    exact (div_le_one hd).mpr (by norm_num at hm; exact hm)
  have hr (z : ℂ) :
      ‖1 * g z + -1 * g (z + 1) + 1 / (N : ℂ) * g (z + q)‖ ≤ 1 / (N : ℝ) ^ 2 := by
    have ha := he (z + 1)
    have hset : MaskPower.taps 1 = ({0, 1} : Finset ℂ) := by
      rw [MaskPower.taps, show Finset.range (1 + 1) = ({0, 1} : Finset ℕ) by decide]
      simp
    rw [MaskPower.mask, hset, Finset.sum_pair zero_ne_one] at ha
    norm_num [MaskPower.weight, Nat.choose, ← sub_eq_add_neg] at ha
    have hc : ‖1 / (N : ℂ) * f (z + q)‖ ≤ 1 := by
      rw [norm_mul, hw]
      exact (mul_le_mul_of_nonneg_left (by simpa using hb (z + q) : ‖f (z + q)‖ ≤ N)
        h₂.le).trans_eq (one_div_mul_cancel hp.ne')
    simp only [g, ← mul_div_assoc, ← add_div, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hd.le, one_mul, neg_one_mul, ← sub_eq_add_neg]
    refine (div_le_div_of_nonneg_right ((norm_add_le ..).trans
      (add_le_add ((norm_sub_rev ..).trans_le ha) hc)) hd.le).trans_eq ?_
    unfold D
    field_simp
    ring
  have H' := H (hf.div_const _) hg hr 0
  have hzero : ‖g 0‖ = 1 / (3 * (N : ℝ)) := by
    rw [show g 0 = f 0 / (D : ℂ) from rfl, norm_div, hx, Complex.norm_real,
      Real.norm_of_nonneg hd.le, pow_one]
    unfold D
    field_simp
  rw [hzero, div_pow, one_pow, div_pow, one_pow, ← pow_mul, ← mul_div_assoc, mul_one,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_pow, ← mul_assoc] at H'
  have hl := mul_lt_mul_of_pos_right hn (pow_pos hp m)
  rw [← pow_succ'] at hl
  exact hl.not_ge ((pow_le_pow_right₀ (by exact_mod_cast hN : (1 : ℝ) ≤ N) h).trans H')

/-- The same constant works at every independent spacing. -/
theorem threshold (m d : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ q : ℂ, Function.Injective (address 1 q) →
    ((∃ B : ℝ, 0 < B ∧ Trial q m d B) ↔ 2 * d ≤ m) ∧ (2 * d ≤ m → Trial q m d K) := by
  obtain ⟨A, ha, h⟩ := independent
  refine ⟨A ^ d, by positivity, ?_⟩
  intro q hi
  suffices hu : 2 * d ≤ m → Trial q m d (A ^ d) by
    refine ⟨⟨?_, fun hn ↦ ⟨A ^ d, by positivity, hu hn⟩⟩, hu⟩
    rintro ⟨B, hb, ht⟩
    exact le_of_not_gt fun hn ↦ small_tap q hn hb ht
  intro hn u v w _ _ _ hs f ε hf hm he x
  have hx : ‖f x‖ ≤ 1 := (hf.norm.le_tsum _ (fun _ _ ↦ norm_nonneg _)).trans hm
  have hu : ‖f x‖ ^ 2 ≤ A * ε := by
    simpa only [mul_one] using (le_mul_of_one_le_left (sq_nonneg _) hs).trans
      (h hi u v w hf hm he x)
  refine (pow_le_pow_of_le_one (norm_nonneg _) hx hn).trans ?_
  rw [pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) hu d

theorem fixed_vs_uniform :
    (∀ u v w : ℂ, ‖u‖ < ‖v‖ + ‖w‖ → ‖v‖ < ‖u‖ + ‖w‖ → ‖w‖ < ‖u‖ + ‖v‖ →
      ∃ K : ℝ, 0 < K ∧ Power 1 (Real.sqrt 2) u v w 3 2 K) ∧
    ¬ ∃ K : ℝ, 0 < K ∧ Trial (Real.sqrt 2) 3 2 K := by
  have hi := (real_address _).mpr irrational_sqrt_two
  exact ⟨fun _ _ _ hu hv hw ↦ (independent_iff hi hw hv hu 3 2).mpr (by decide),
    fun ⟨_, hk, ht⟩ ↦ small_tap _ (by decide) hk ht⟩

/-- A zero of the symbol with a small derivative in the tilted direction. -/
theorem tilted_zero (u v w : ℂ) (hw : 0 < ‖w‖) (hwv : ‖w‖ ≤ ‖v‖)
    (hvu : ‖v‖ ≤ ‖u‖) (hg : ‖u‖ < ‖v‖ + ‖w‖) :
    ∃ X Y : ℂ, ‖X‖ = 1 ∧ ‖Y‖ = 1 ∧ u + v * X + w * Y = 0 ∧
      ‖w * Y - ((‖w‖ / ‖v‖ : ℝ) : ℂ) * (v * X)‖ ≤ 2 * √(‖w‖ * (‖v‖ + ‖w‖ - ‖u‖)) := by
  obtain ⟨r, s, t, hr, hs, ht, h⟩ := cancellation (by linarith) (by linarith) hg
  have hv := hw.trans_le hwv
  have hu := hv.trans_le hvu
  have hr₀ := norm_pos_iff.mp (hr.symm ▸ hu : 0 < ‖r‖)
  have hv₀ := norm_pos_iff.mp hv
  have hw₀ := norm_pos_iff.mp hw
  let X := s * u / (r * v)
  let Y := t * u / (r * w)
  have hx : ‖X‖ = 1 := by
    unfold X
    rw [norm_div, norm_mul, norm_mul, hs, hr, mul_comm, div_self (by positivity)]
  have hy : ‖Y‖ = 1 := by
    unfold Y
    rw [norm_div, norm_mul, norm_mul, ht, hr, mul_comm, div_self (by positivity)]
  have he : u + v * X + w * Y = 0 := by
    unfold X Y
    field_simp
    linear_combination u * h
  refine ⟨X, Y, hx, hy, he, ?_⟩
  have hd := tilt (hX := hx) (hY := hy) (u := u) (v := v) (w := w) hw hwv rfl rfl rfl
  rw [diff_symbol, symbol_ev, he, norm_zero, add_zero] at hd
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hw.le (sub_nonneg.mpr hg.le))]
  linarith only [hd]

#print axioms tilted_zero
#print axioms real_criterion
#print axioms threshold
#print axioms fixed_vs_uniform

end TDCSG.Walls.TriangleUniformReview
