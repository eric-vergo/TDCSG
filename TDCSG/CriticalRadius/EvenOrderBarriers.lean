/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CapBarriers
public import TDCSG.CriticalRadius.Eight
public import TDCSG.CriticalRadius.Ten
public import TDCSG.CriticalRadius.Twelve

/-!
# Cap barriers at orders 8, 10, and 12

The absolute coordinates of the root directions and the limiting cap dimensions give
finiteness below the respective critical radii.
-/

@[expose] public section

open Complex
open scoped Real goldenRatio

namespace TDCSG.CriticalRadius

private theorem capDirection_of_half {m : ℕ} (hm : 0 < m) {ζ u : ℂ}
    {H : Prop} {A U B V : ℝ} (hζ : IsPrimitiveRoot ζ (2 * m)) (hhalf : ζ ^ m = -1)
    (hu : u ^ (2 * m) = 1)
    (hshape : ∀ k < m, CapDirection H A U B V |(ζ ^ k).im| |(ζ ^ k).re|) :
    CapDirection H A U B V |u.im| |u.re| := by
  let : NeZero (2 * m) := ⟨by omega⟩
  obtain ⟨k, hk, rfl⟩ := hζ.eq_pow_of_pow_eq_one hu
  by_cases hk' : k < m
  · exact hshape k hk'
  have he : ζ ^ k = -(ζ ^ (k - m)) := by
    calc
      ζ ^ k = ζ ^ ((k - m) + m) := by
        congr 1
        omega
      _ = -(ζ ^ (k - m)) := by rw [pow_add, hhalf, mul_neg_one]
  rw [he, neg_im, neg_re, abs_neg, abs_neg]
  exact hshape (k - m) (by omega)

private theorem capDirection_eight (u : ℂ) (hu : u ^ 8 = 1) :
    CapDirection True (√2 / 2) (√2 / 2) 1 1 |u.im| |u.re| := by
  have hζ : IsPrimitiveRoot Eight.zeta 8 := Complex.isPrimitiveRoot_exp 8 (by decide)
  have hhalf : Eight.zeta ^ 4 = -1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Eight.zeta_sq, I_sq]
  refine capDirection_of_half (m := 4) (by decide) hζ hhalf hu fun k hk ↦ ?_
  have hpos : 0 ≤ √(2 : ℝ) / 2 := by positivity
  have hz3 : Eight.zeta ^ 3 = Eight.zeta * I := by
    rw [← Eight.zeta_sq]
    ring
  interval_cases k
  · exact .inl (by simp)
  · exact .inr (.inr (.inl (by simp [Eight.zeta_eq, abs_of_nonneg hpos])))
  · exact .inr (.inl (by simp [Eight.zeta_sq]))
  · refine .inr (.inr (.inl ?_))
    rw [hz3, Eight.zeta_eq]
    simp [mul_im, mul_re, abs_of_nonneg hpos]

private theorem capDirection_twelve (u : ℂ) (hu : u ^ 12 = 1) :
    CapDirection True (√3 / 2) (1 / 2) (1 / 2) (√3 / 2) |u.im| |u.re| := by
  have hζ : IsPrimitiveRoot Twelve.zeta 12 := Complex.isPrimitiveRoot_exp 12 (by decide)
  have hhalf : Twelve.zeta ^ 6 = -1 := by
    rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, Twelve.zeta_cube, I_sq]
  refine capDirection_of_half (m := 6) (by decide) hζ hhalf hu fun k hk ↦ ?_
  have hpos : 0 ≤ √(3 : ℝ) / 2 := by positivity
  have hz4 : Twelve.zeta ^ 4 = Twelve.zeta * I := by
    rw [← Twelve.zeta_cube]
    ring
  have hz5 : Twelve.zeta ^ 5 = Twelve.zeta ^ 2 * I := by
    rw [← Twelve.zeta_cube]
    ring
  interval_cases k
  · exact .inl (by simp)
  · exact .inr (.inr (.inr (by norm_num [Twelve.zeta_eq, abs_of_nonneg hpos])))
  · exact .inr (.inr (.inl (by norm_num [Twelve.zeta_sq, abs_of_nonneg hpos])))
  · exact .inr (.inl (by simp [Twelve.zeta_cube]))
  · refine .inr (.inr (.inl ?_))
    rw [hz4, Twelve.zeta_eq]
    norm_num [mul_im, mul_re, abs_of_nonneg hpos]
  · refine .inr (.inr (.inr ?_))
    rw [hz5, Twelve.zeta_sq]
    norm_num [mul_im, mul_re, abs_of_nonneg hpos]

/-- The group at matching order eight is finite strictly below its cap threshold. -/
theorem finite_GG_eight_of_lt {r : ℝ} (hr : r < √(10 - 5 * √2)) :
    Finite (GG 8 8 r r) := by
  rcases lt_or_ge r 0 with hr₀ | hr₀
  · exact finite_GG_of_lt_one 8 (by linarith)
  let Rc := √(10 - 5 * √2) / 2
  obtain ⟨hslo, hshi⟩ := Eight.sqrt_two_bounds
  have hs2 : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrc2 : Rc ^ 2 = (10 - 5 * √2) / 4 := by
    dsimp [Rc]
    rw [div_pow, Real.sq_sqrt (by linarith), show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hrc : Rc < 7 / 8 := by
    dsimp [Rc]
    have h : √(10 - 5 * √2) < (7 : ℝ) / 4 :=
      (Real.sqrt_lt' (by norm_num)).2 (by linarith)
    linarith
  have hi : I ^ 8 = 1 := by
    rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, I_sq]
    norm_num
  have hirr : Irrational ((√2 / 2) / (1 : ℝ)) := by
    simpa using (irrational_div_natCast_iff (x := √2) (n := 2)).2
      ⟨by decide, irrational_sqrt_two⟩
  refine finite_GG_of_cap_barriers (Rc := Rc) (ζ := I) (Y := 3 * √2 / 4 - 1)
    (by decide) hi (by simp) hr₀ (div_lt_div_of_pos_right hr (by norm_num))
    (by linarith) (by norm_num) (by linarith) hirr capDirection_eight
    (fun _ ↦ ⟨1, by norm_num⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linarith
  · rw [hrc2]
    nlinarith only [hs2]
  · linarith
  · linarith
  · linarith
  · intro _
    refine ⟨by linarith, ?_⟩
    rw [hrc2]
    nlinarith only [hs2]
  · exact .inl (by linarith)

/-- The group at matching order twelve is finite strictly below its cap threshold. -/
theorem finite_GG_twelve_of_lt {r : ℝ} (hr : r < √(40 - 22 * √3)) :
    Finite (GG 12 12 r r) := by
  rcases lt_or_ge r 0 with hr₀ | hr₀
  · exact finite_GG_of_lt_one 12 (by linarith)
  let Rc := √(40 - 22 * √3) / 2
  obtain ⟨hslo, hshi⟩ := Twelve.sqrt_three_bounds
  have hs2 : (√(3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrc2 : Rc ^ 2 = (40 - 22 * √3) / 4 := by
    dsimp [Rc]
    rw [div_pow, Real.sq_sqrt (by linarith), show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hrc : Rc < 7 / 10 := by
    dsimp [Rc]
    have h : √(40 - 22 * √3) < (7 : ℝ) / 5 :=
      (Real.sqrt_lt' (by norm_num)).2 (by linarith)
    linarith
  have hi : I ^ 12 = 1 := by
    rw [show (12 : ℕ) = 2 * 6 by decide, pow_mul, I_sq]
    norm_num
  have hirr : Irrational ((√3 / 2) / ((1 : ℝ) / 2)) := by
    rw [show (√3 / 2) / ((1 : ℝ) / 2) = √3 by ring]
    simpa only [Nat.cast_ofNat] using Nat.prime_three.irrational_sqrt
  refine finite_GG_of_cap_barriers (Rc := Rc) (ζ := I) (Y := (9 - 5 * √3) / 4)
    (by decide) hi (by simp) hr₀ (div_lt_div_of_pos_right hr (by norm_num))
    (by linarith) (by norm_num) (by linarith) hirr capDirection_twelve
    (fun _ ↦ ⟨2, by norm_num⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linarith
  · rw [hrc2]
    nlinarith only [hs2]
  · linarith
  · linarith
  · linarith
  · intro _
    refine ⟨by linarith, ?_⟩
    rw [hrc2]
    nlinarith only [hs2]
  · exact .inl (by linarith)


private noncomputable def tenB : ℝ := √((3 - φ) / 4)

private noncomputable def tenA : ℝ := φ * tenB

private theorem tenB_pos : 0 < tenB := Real.sqrt_pos_of_pos (by linarith [Real.goldenRatio_lt_two])

private theorem tenA_pos : 0 < tenA := mul_pos Real.goldenRatio_pos tenB_pos

private theorem tenB_sq : tenB ^ 2 = (3 - φ) / 4 :=
  Real.sq_sqrt (by linarith [Real.goldenRatio_lt_two])

private theorem tenA_sq : tenA ^ 2 = (2 + φ) / 4 := by
  rw [tenA, mul_pow, tenB_sq]
  linear_combination ((2 - φ) / 4) * Real.goldenRatio_sq

private theorem tenA_mul_tenB : tenA * tenB = (2 * φ - 1) / 4 := by
  rw [tenA, mul_assoc, ← sq, tenB_sq]
  linear_combination (-1 / 4 : ℝ) * Real.goldenRatio_sq

private theorem abs_im_eq_of_norm_eq_one {u : ℂ} {a b : ℝ} (hu : ‖u‖ = 1)
    (hy : |u.re| = b) (ha : 0 ≤ a) (he : a ^ 2 + b ^ 2 = 1) : |u.im| = a := by
  apply (pow_left_inj₀ (abs_nonneg _) ha (by decide : 2 ≠ 0)).1
  have h := Complex.sq_norm_sub_sq_re u
  rw [hu] at h
  have hre := congrArg (fun v : ℝ ↦ v ^ 2) hy
  rw [sq_abs] at hre ⊢
  nlinarith only [h, hre, he]

private theorem fifthRootAbsIm_eq_tenA {u : ℂ} (hu : ‖u‖ = 1)
    (hy : |u.re| = (φ - 1) / 2) : |u.im| = tenA := by
  apply abs_im_eq_of_norm_eq_one hu hy tenA_pos.le
  rw [tenA_sq]
  linear_combination (1 / 4 : ℝ) * Real.goldenRatio_sq

private theorem fifthRootAbsIm_eq_tenB {u : ℂ} (hu : ‖u‖ = 1)
    (hy : |u.re| = φ / 2) : |u.im| = tenB := by
  apply abs_im_eq_of_norm_eq_one hu hy tenB_pos.le
  rw [tenB_sq]
  linear_combination (1 / 4 : ℝ) * Real.goldenRatio_sq

private theorem abs_re_zeta_five : |Five.zeta.re| = (φ - 1) / 2 := by
  rw [Five.re_zeta, abs_of_nonneg (by linarith [Real.one_lt_goldenRatio])]

private theorem capDirection_ten (u : ℂ) (hu : u ^ 10 = 1) :
    CapDirection False tenA ((φ - 1) / 2) tenB (φ / 2) |u.im| |u.re| := by
  let ζ := -Five.zeta ^ 3
  have hζ : IsPrimitiveRoot ζ 10 := by
    rw [show ζ = exp (2 * π * I / 10) from Ten.exp_two_pi_I_div_ten.symm]
    simpa only [Nat.cast_ofNat] using Complex.isPrimitiveRoot_exp 10 (by decide)
  have hhalf : ζ ^ 5 = -1 := calc
    ζ ^ 5 = -(Five.zeta ^ 15) := by
      dsimp [ζ]
      ring
    _ = -1 := by rw [← Five.zeta_pow_mod 15, pow_zero]
  have hζ2 : ζ ^ 2 = Five.zeta := calc
    ζ ^ 2 = Five.zeta ^ 6 := by
      dsimp [ζ]
      ring
    _ = Five.zeta := by rw [← Five.zeta_pow_mod 6, pow_one]
  have hζ3 : ζ ^ 3 = -(Five.zeta ^ 4) := calc
    ζ ^ 3 = -(Five.zeta ^ 9) := by
      dsimp [ζ]
      ring
    _ = -(Five.zeta ^ 4) := by rw [← Five.zeta_pow_mod 9]
  have hζ4 : ζ ^ 4 = Five.zeta ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hζ2]
  have hnorm (k : ℕ) : ‖Five.zeta ^ k‖ = 1 := by rw [norm_pow, Five.norm_zeta, one_pow]
  have hA4 : |(Five.zeta ^ 4).re| = (φ - 1) / 2 := by
    rw [Five.re_zeta_pow_four, abs_of_nonneg (by linarith [Real.one_lt_goldenRatio])]
  have hB2 : |(Five.zeta ^ 2).re| = φ / 2 := by
    rw [Five.re_zeta_sq, neg_div, abs_neg, abs_of_nonneg (by positivity)]
  have hB3 : |(Five.zeta ^ 3).re| = φ / 2 := by
    rw [Five.re_zeta_pow_three, neg_div, abs_neg, abs_of_nonneg (by positivity)]
  refine capDirection_of_half (m := 5) (by decide) hζ hhalf hu fun k hk ↦ ?_
  interval_cases k
  · exact .inl (by simp)
  · refine .inr (.inr (.inr ?_))
    simp only [pow_one, show ζ = -(Five.zeta ^ 3) from rfl, neg_im, neg_re, abs_neg]
    exact ⟨fifthRootAbsIm_eq_tenB (hnorm 3) hB3, hB3⟩
  · rw [hζ2]
    exact .inr (.inr (.inl ⟨fifthRootAbsIm_eq_tenA Five.norm_zeta abs_re_zeta_five,
      abs_re_zeta_five⟩))
  · refine .inr (.inr (.inl ?_))
    simp only [hζ3, neg_im, neg_re, abs_neg]
    exact ⟨fifthRootAbsIm_eq_tenA (hnorm 4) hA4, hA4⟩
  · rw [hζ4]
    exact .inr (.inr (.inr ⟨fifthRootAbsIm_eq_tenB (hnorm 2) hB2, hB2⟩))

/-- The group at matching order ten is finite strictly below its cap threshold. -/
theorem finite_GG_ten_of_lt {r : ℝ} (hr : r < √(4 - φ)) : Finite (GG 10 10 r r) := by
  rcases lt_or_ge r 0 with hr₀ | hr₀
  · exact finite_GG_of_lt_one 10 (by linarith)
  let Rc := √(4 - φ) / 2
  have hφlo : 8 / 5 < φ := by
    have h : (11 : ℝ) / 5 < √5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    change _ < (1 + √5) / 2
    linarith
  have hφhi : φ < 5 / 3 := by
    have h : √5 < (7 : ℝ) / 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    change (1 + √5) / 2 < _
    linarith
  have hrc2 : Rc ^ 2 = (4 - φ) / 4 := by
    dsimp [Rc]
    rw [div_pow, Real.sq_sqrt (by linarith), show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hrc : Rc < 4 / 5 := by
    dsimp [Rc]
    have h : √(4 - φ) < (8 : ℝ) / 5 := (Real.sqrt_lt' (by norm_num)).2 (by linarith)
    linarith
  have hBA : tenB < tenA := by
    have hφ := Real.one_lt_goldenRatio
    rw [tenA]
    simpa using mul_lt_mul_of_pos_right hφ tenB_pos
  have hB : (1 : ℝ) / 2 < tenB :=
    (Real.lt_sqrt (by norm_num)).2 (by linarith)
  have hζ : Five.zeta ^ 10 = 1 := by
    rw [show (10 : ℕ) = 5 * 2 by decide, pow_mul, Five.zeta_pow_five, one_pow]
  have hζim : Five.zeta.im ≠ 0 := by
    have h := fifthRootAbsIm_eq_tenA Five.norm_zeta abs_re_zeta_five
    intro hz
    rw [hz, abs_zero] at h
    exact tenA_pos.ne' h.symm
  have hirr : Irrational (tenA / tenB) := by
    rw [tenA, mul_div_cancel_right₀ _ tenB_pos.ne']
    exact Real.goldenRatio_irrational
  refine finite_GG_of_cap_barriers (Rc := Rc) (ζ := Five.zeta) (Y := φ / 2 - 3 / 4)
    (by decide) hζ hζim hr₀ (div_lt_div_of_pos_right hr (by norm_num)) tenA_pos tenB_pos
    (by linarith) hirr capDirection_ten False.elim ?_ ?_ ?_ ?_ ?_ False.elim ?_
  · linarith
  · rw [hrc2]
    nlinarith only [tenA_sq, tenB_sq, tenA_mul_tenB, Real.goldenRatio_sq]
  · linarith
  · linarith
  · linarith
  · refine .inr ⟨not_false, by linarith, by linarith, ?_⟩
    rw [hrc2]
    nlinarith only [tenA_sq, tenB_sq, tenA_mul_tenB, Real.goldenRatio_sq]

end TDCSG.CriticalRadius

end
