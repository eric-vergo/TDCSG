/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.CyclotomicSize
public import TDCSG.Tensor.StripRecoveryLocation
import TDCSG.CriticalRadius.LineDegree

/-!
# A calibrated projection with a height gap

A quadratic product removes the auxiliary square root before applying the field norm.
The other physical factor has a bound independent of depth in a bounded window.
-/

@[expose] public section

open Complex Metric Set TDCSG.Tensor.StripRecovery
open scoped ComplexConjugate

namespace TDCSG.CriticalRadius

variable {n p : ℕ} {H R : ℝ} {z w : ℂ}

theorem CyclotomicSize.mem_field (hz : CyclotomicSize n H z) : z ∈ cyclotomicField n := by
  obtain ⟨u, rfl, -⟩ := hz
  exact u.property

theorem CyclotomicSize.of_pow_eq_one (hn : n ≠ 0) (hz : z ^ n = 1) :
    CyclotomicSize n 1 z := by
  let : NeZero n := ⟨hn⟩
  obtain ⟨i, -, rfl⟩ := (isPrimitiveRoot_factor hn).eq_pow_of_pow_eq_one hz
  exact factor_pow hn i

/-- Every fixed bound on all conjugates gives a finite list of candidates. -/
theorem finite_cyclotomicSize (hn : 3 ≤ n) (H : ℝ) :
    {z | CyclotomicSize n H z}.Finite := by
  let D := (2 * |H| + 1) ^ (n.totient / 2 - 1)
  have hD : 0 < D := by unfold D; positivity
  let U := {z | CyclotomicSize n H z}
  have hball (x : ℂ) : (U ∩ ball x (1 / D / 2)).Finite := by
    apply Set.Subsingleton.finite
    rintro a ⟨ha, hax⟩ b ⟨hb, hbx⟩
    by_contra h
    have ht : dist a b < 1 / D := by
      linarith [dist_triangle_right a b x, mem_ball.mp hax, mem_ball.mp hbx]
    have hs := (CyclotomicSize.sub ha hb).mono
      (show H + H ≤ 2 * |H| + 1 by linarith [le_abs_self H])
    rw [dist_eq_norm, lt_div_iff₀ hD] at ht
    exact ht.not_ge (hs.one_le_mul_pow hn (sub_ne_zero.mpr h))
  obtain ⟨T, hT⟩ := (isCompact_closedBall (0 : ℂ) H).elim_finite_subcover
    (fun x ↦ ball x (1 / D / 2)) (fun _ ↦ isOpen_ball)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_ball_self (by positivity)⟩)
  refine ((Finset.finite_toSet T).biUnion fun x _ ↦ hball x).subset ?_
  intro z hz
  have h : z ∈ closedBall (0 : ℂ) H := by
    rw [mem_closedBall, dist_zero_right]
    exact CyclotomicSize.norm_le hz
  obtain ⟨x, hx, hxz⟩ := mem_iUnion₂.mp (hT h)
  exact mem_iUnion₂.mpr ⟨x, hx, hz, hxz⟩

namespace ProjectionHeight

/-- Slope of the calibrated coordinate for the rotation of order `n`. -/
noncomputable def slope (n p : ℕ) : ℝ := -2 * Real.sqrt p * (Letter.factor n .a).im

private theorem trace_mem (hz : z ∈ cyclotomicField n) :
    (↑(2 * z.re) : ℂ) ∈ cyclotomicField n ∧
    (↑(-4 * (Letter.factor n .a).im * z.im) : ℂ) ∈ cyclotomicField n := by
  have hq : Letter.factor n .a ∈ cyclotomicField n :=
    IntermediateField.subset_adjoin _ _ (mem_singleton _)
  have h := mul_mem (sub_mem hq (conj_mem_cyclotomicField hq))
    (sub_mem hz (conj_mem_cyclotomicField hz))
  rw [sub_conj, sub_conj, mul_mul_mul_comm, I_mul_I] at h
  refine ⟨by rw [← add_conj]; exact add_mem hz (conj_mem_cyclotomicField hz), ?_⟩
  convert h using 1
  push_cast
  ring

private theorem coord_ne_zero (hn : 3 ≤ n) {t : ℝ} (ht : (t : ℂ) ∉ cyclotomicField n)
    (hz : z ∈ cyclotomicField n) (hne : z ≠ 0) :
    coord (-2 * t * (Letter.factor n .a).im) z ≠ 0 := by
  intro he
  unfold coord at he
  by_cases hi : z.im = 0
  · exact hne (Complex.ext (by simpa only [hi, mul_zero, add_zero, zero_re] using he) hi)
  obtain ⟨ha, hb⟩ := trace_mem hz
  have hq := im_factor_a_ne_zero hn
  apply ht
  have h : (t : ℂ) = -↑(2 * z.re) / ↑(-4 * (Letter.factor n .a).im * z.im) := by
    rw [eq_div_iff (by exact_mod_cast (show -4 * (Letter.factor n .a).im * z.im ≠ 0 by
      exact mul_ne_zero (mul_ne_zero (by norm_num) hq) hi))]
    rw [← ofReal_mul, ← ofReal_neg, ofReal_inj]
    linarith
  rw [h]
  exact (cyclotomicField n).div_mem (neg_mem ha) hb

/-- The same coordinate separates the whole field, with no depth bound. -/
theorem injOn_coord (hn : 3 ≤ n) (hp : (↑(Real.sqrt p) : ℂ) ∉ cyclotomicField n) :
    InjOn (coord (slope n p)) (cyclotomicField n : Set ℂ) := by
  intro x hx y hy he
  by_contra h
  apply coord_ne_zero hn hp (sub_mem hx hy) (sub_ne_zero.mpr h)
  simp only [coord, slope, sub_re, sub_im] at he ⊢
  linarith

private theorem product_size (hn : 3 ≤ n) (p : ℕ) (hz : CyclotomicSize n H z) :
    CyclotomicSize n ((4 + 16 * p) * H ^ 2)
      (↑(2 * coord (slope n p) z * (2 * coord (-slope n p) z)) : ℂ) := by
  have hq : CyclotomicSize n 1 (Letter.factor n .a) := by
    simpa only [pow_one] using CyclotomicSize.factor_pow (n := n) (by omega) 1
  have hp : CyclotomicSize n p (p : ℂ) :=
    ⟨p, map_natCast (cyclotomicField n).val p, isIntegral_natCast p, fun φ ↦ by
      simp only [map_natCast, norm_natCast]; exact le_rfl⟩
  have ha := hz.add hz.conj
  have hb := (hq.sub hq.conj).mul (hz.sub hz.conj)
  have h := (ha.mul ha).sub (hp.mul (hb.mul hb))
  rw [add_conj, sub_conj, sub_conj, mul_mul_mul_comm _ I _ I, I_mul_I] at h
  convert h using 1
  · ring
  · have he : (↑(Real.sqrt p) : ℂ) ^ 2 = p := by
      rw [← ofReal_pow, Real.sq_sqrt (by positivity), ofReal_natCast]
    simp only [coord, slope]
    push_cast
    linear_combination -16 * (↑(Letter.factor n .a).im : ℂ) ^ 2 * (↑z.im : ℂ) ^ 2 * he

/-- The depth factor is quadratic raised to half the field degree minus one. -/
theorem one_le_coord (hn : 3 ≤ n) (hp : (↑(Real.sqrt p) : ℂ) ∉ cyclotomicField n)
    (hz : CyclotomicSize n H z) (hr : ‖z‖ ≤ R) (hne : z ≠ 0) :
    1 ≤ 2 * |coord (slope n p) z| * ((2 + 4 * Real.sqrt p) * R) *
      ((4 + 16 * p : ℝ) * H ^ 2) ^ (n.totient / 2 - 1) := by
  have hp' : (↑(-Real.sqrt p) : ℂ) ∉ cyclotomicField n := by
    rw [ofReal_neg]
    exact fun h ↦ hp (by simpa using neg_mem h)
  have h₁ : coord (slope n p) z ≠ 0 := coord_ne_zero hn hp hz.mem_field hne
  have h₂ : coord (-slope n p) z ≠ 0 := by
    rw [show -slope n p = -2 * -Real.sqrt p * (Letter.factor n .a).im by unfold slope; ring]
    exact coord_ne_zero hn hp' hz.mem_field hne
  have hy : |coord (-slope n p) z| ≤ R + 2 * Real.sqrt p * 1 * R := by
    have hq := abs_im_le_norm (Letter.factor n .a)
    rw [Letter.norm_factor] at hq
    refine (abs_add_le _ _).trans (add_le_add ((abs_re_le_norm _).trans hr) ?_)
    simp only [slope, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos
      (by norm_num : (0 : ℝ) < 2)]
    gcongr
    exact (abs_im_le_norm _).trans hr
  have h := (product_size hn p hz).one_le_mul_pow hn (ofReal_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero two_ne_zero h₁) (mul_ne_zero two_ne_zero h₂)))
  rw [norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos
    (by norm_num : (0 : ℝ) < 2)] at h
  refine h.trans ?_
  gcongr 2
  linarith


/-- Inverse of the certified gap for conjugate difference bound `H` and diameter `R`. -/
noncomputable def scale (n p : ℕ) (H R : ℝ) : ℝ :=
  2 * ((2 + 4 * Real.sqrt p) * R) * ((4 + 16 * p : ℝ) * H ^ 2) ^ (n.totient / 2 - 1)

theorem separation (hn : 3 ≤ n) (hp : (↑(Real.sqrt p) : ℂ) ∉ cyclotomicField n)
    (hz : CyclotomicSize n H z) (hw : CyclotomicSize n H w) (hr : dist z w ≤ R)
    (hne : z ≠ w) :
    1 ≤ |coord (slope n p) z - coord (slope n p) w| * scale n p (2 * H) R := by
  have h := one_le_coord hn hp (hz.sub hw) (dist_eq_norm z w ▸ hr) (sub_ne_zero.mpr hne)
  rw [show coord (slope n p) (z - w) = coord (slope n p) z - coord (slope n p) w by
    simp only [coord, sub_re, sub_im]; ring] at h
  refine h.trans_eq ?_
  unfold scale
  rw [two_mul H]
  ring

/-- A readout within strictly half the gap identifies a unique candidate. -/
theorem decode (hn : 3 ≤ n) (hp : (↑(Real.sqrt p) : ℂ) ∉ cyclotomicField n)
    (hz : CyclotomicSize n H z) (hw : CyclotomicSize n H w) (hr : dist z w ≤ R)
    (a : ℝ) (ha : |coord (slope n p) z - a| * scale n p (2 * H) R < 1 / 2)
    (hb : |coord (slope n p) w - a| * scale n p (2 * H) R < 1 / 2) : z = w := by
  by_contra h
  have hR := dist_nonneg.trans hr
  have hd : 0 ≤ scale n p (2 * H) R := by unfold scale; positivity
  have ht := mul_le_mul_of_nonneg_right
    (abs_sub_le (coord (slope n p) z) a (coord (slope n p) w)) hd
  rw [abs_sub_comm a, add_mul] at ht
  linarith [separation hn hp hz hw hr h]

private theorem field_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) :
    cyclotomicField a ≤ cyclotomicField b := by
  apply IntermediateField.adjoin_le_iff.mpr
  apply singleton_subset_iff.mpr
  apply (CyclotomicSize.of_pow_eq_one hb _).mem_field
  have ha := ne_zero_of_dvd_ne_zero hb hab
  obtain ⟨i, rfl⟩ := hab
  rw [pow_mul, (isPrimitiveRoot_factor ha).pow_eq_one, one_pow]

/-- The square root of two is excluded even after adjoining fourth roots to the
fivefold and tenfold fields. Otherwise the degree-eight field would contain a
primitive fortieth root and have degree at least sixteen. -/
theorem sqrt_two_notMem (hn : n ∣ 20) :
    (↑(Real.sqrt 2) : ℂ) ∉ cyclotomicField n := by
  intro he
  let K := cyclotomicField 20
  have hs : (↑(Real.sqrt 2) : ℂ) ∈ K := field_le_of_dvd (by decide) hn he
  let q := Letter.factor 8 .a
  have hq : IsPrimitiveRoot q 8 := isPrimitiveRoot_factor (by decide)
  have h₄ : q ^ 4 = -1 := by
    have h : (q ^ 4) ^ 2 = 1 := by rw [← pow_mul]; exact hq.pow_eq_one
    exact (sq_eq_one_iff.mp h).resolve_left (hq.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have h₂ : q ^ 2 ∈ K := by
    have h : (q ^ 2) ^ 20 = 1 := by
      rw [← pow_mul]; exact (hq.pow_eq_one_iff_dvd _).mpr (by decide)
    exact (CyclotomicSize.of_pow_eq_one (by decide : 20 ≠ 0) h).mem_field
  have hsq : (1 + q ^ 2) ^ 2 = ((↑(Real.sqrt 2) : ℂ) * q) ^ 2 := by
    rw [mul_pow, ← ofReal_pow, Real.sq_sqrt (by norm_num), ofReal_ofNat]
    linear_combination h₄
  have hmul : (↑(Real.sqrt 2) : ℂ) * q ∈ K := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq.symm with h | h <;> rw [h]
    · exact add_mem (one_mem _) h₂
    · exact neg_mem (add_mem (one_mem _) h₂)
  have hqK : q ∈ K := by
    have hs₀ : (↑(Real.sqrt 2) : ℂ) ≠ 0 := by rw [ofReal_ne_zero]; positivity
    simpa only [mul_div_cancel_left₀ _ hs₀] using K.div_mem hmul hs
  have h20 : Letter.factor 20 .a ∈ K := IntermediateField.subset_adjoin _ _ (mem_singleton _)
  have h40 := hq.pow_mul_pow_lcm (isPrimitiveRoot_factor (by decide : 20 ≠ 0))
    (by decide) (by decide)
  have hle : cyclotomicField 40 ≤ K := by
    apply IntermediateField.adjoin_le_iff.mpr
    apply singleton_subset_iff.mpr
    let : NeZero (Nat.lcm 8 20) := ⟨by decide⟩
    obtain ⟨j, -, hj⟩ := h40.eq_pow_of_pow_eq_one
      (isPrimitiveRoot_factor (by decide : 40 ≠ 0)).pow_eq_one
    rw [← hj]
    exact pow_mem (mul_mem (pow_mem hqK _) (pow_mem h20 _)) _
  have hd := IntermediateField.finrank_dvd_of_le_right hle
  unfold K at hd
  rw [finrank_cyclotomicField_of_ne_zero (by decide),
    finrank_cyclotomicField_of_ne_zero (by decide)] at hd
  exact (by decide : ¬ (40 : ℕ).totient ∣ (20 : ℕ).totient) hd

end ProjectionHeight

end TDCSG.CriticalRadius

end
