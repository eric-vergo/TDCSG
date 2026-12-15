/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.TwelfthGap
public import TDCSG.Physics.DoublingChain

/-!
# Finite precision for real half-weight readings
-/

@[expose] public section

open ComplexConjugate

namespace TDCSG.Continuation.RealThermal.Half.Twelfth

open ThermalCover

variable {N M H : ℕ} [NeZero N] [NeZero M] {χ : DirichletCharacter ℂ N}
  {ψ : DirichletCharacter ℂ M}

private theorem digit_bound : ∀ i : Fin 13,
    |(digit i : ℤ) - 2| + 2 * |(radical i : ℤ) - 2| ≤ 2 := by
  decide +kernel

/-- A prefix starting with the forced digit has its centre at the first term. -/
theorem forward_center {X : ℕ → ℕ} (hx : Row X) (ho : X 1 = 0) (n : ℕ) :
    |forward (read X) 0 (n + 1) - 2 ^ (n + 1)| +
      2 * |forward (root X) 0 (n + 1)| ≤ 2 ^ (n + 1) - 2 := by
  induction n with
  | zero =>
    simp only [forward, read, root, ho]
    decide +kernel
  | succ n ih =>
    have hd : |read X (n + 1 + 1)| + 2 * |root X (n + 1 + 1)| ≤ 2 :=
      digit_bound ⟨_, hx.mem _⟩
    rw [forward, forward.eq_2 (x := root X), pow_succ (2 : ℤ) (n + 1)]
    simp only [Pi.zero_apply, sub_zero]
    simp only [abs_eq_max_neg] at ih hd ⊢
    omega

private theorem period_pos (n : ℕ) [NeZero n] : 0 < 2 ^ n - 1 :=
  Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (NeZero.ne n))

private theorem cast_period (n : ℕ) : ((2 ^ n - 1 : ℕ) : ℝ) = 2 ^ n - 1 := by
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
  push_cast
  rfl

/-- Exact integral numerator at the period denominator, with both coordinates
controlled around the forced initial term. -/
theorem reading_coordinates (hu : Allowed (fun i : ℕ ↦ χ i))
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 12) :
    ∃ a b : ℤ, ((2 : ℝ) ^ N - 1) * (kernel χ (1 / 2)).re = a + b * (tr ζ).re ∧
      |2 * a - (2 ^ N - 1)| + 4 * |b| ≤ (2 : ℤ) ^ N - 1 ∧
      (N ≠ 1 → |2 * a - (2 ^ N - 1)| + 4 * |b| ≤ (2 : ℤ) ^ N - 3) := by
  obtain ⟨X, hX, ho, _, hx, _⟩ := encode hζ hu (by simp)
    (by intro i j; rw [Nat.cast_mul, map_mul])
  have hs := scaled (χ := χ) hx (dvd_refl N)
  rw [tr, Complex.add_conj,
    show (2 : ℂ) ^ N * (1 - (1 / 2 : ℂ) ^ N) = 2 ^ N - 1 by
      rw [div_pow, one_pow]; field_simp] at hs
  have hr := congrArg Complex.re hs
  rw [show (2 : ℂ) ^ N - 1 = ↑((2 : ℝ) ^ N - 1) by push_cast; rfl,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.add_re, Complex.intCast_re,
    ← Complex.ofReal_intCast, Complex.re_ofReal_mul] at hr
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    cases n with
    | zero =>
      have he : forward (read X) 0 1 = 2 ∧ forward (root X) 0 1 = 0 := by
        simp only [forward, read, root, ho]
        decide +kernel
      rw [he.1, he.2] at hr
      refine ⟨1, 0, ?_, by norm_num⟩
      norm_num at hr ⊢
      linarith
    | succ n =>
      have hl : read X (n + 1 + 1) = 0 ∧ root X (n + 1 + 1) = 0 := by
        apply independent (square hζ)
        rw [← hx, (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)]
        simp [χ.map_zero' (by omega)]
      refine ⟨forward (read X) 0 (n + 1), forward (root X) 0 (n + 1), ?_, ?_⟩
      · rw [forward, forward.eq_2 (x := root X), hl.1, hl.2] at hr
        simp only [Pi.zero_apply, add_zero, sub_zero] at hr
        push_cast at hr
        linear_combination hr / 2
      have hb := forward_center hX ho n
      rw [pow_succ (2 : ℤ) (n + 1)]
      simp only [abs_eq_max_neg] at hb ⊢
      omega

private theorem common_coordinates (hu : Allowed (fun i : ℕ ↦ χ i))
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 12) (hd : 2 ^ N - 1 ∣ H) :
    ∃ a b : ℤ, (H : ℝ) * (kernel χ (1 / 2)).re = a + b * (tr ζ).re ∧
      |2 * a - H| + 4 * |b| ≤ (H : ℤ) := by
  obtain ⟨a, b, he, hb, _⟩ := reading_coordinates hu hζ
  obtain ⟨k, rfl⟩ := hd
  refine ⟨k * a, k * b, ?_, ?_⟩
  · rw [Nat.cast_mul, cast_period]
    push_cast
    linear_combination (k : ℝ) * he
  rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
  push_cast
  rw [show 2 * ((k : ℤ) * a) - (2 ^ N - 1) * k = k * (2 * a - (2 ^ N - 1)) by ring,
    abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg k)]
  linarith only [mul_le_mul_of_nonneg_left hb (Int.natCast_nonneg k)]

private theorem trace_square {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 12) : (tr ζ).re ^ 2 = 3 := by
  have h := square hζ
  rw [tr, Complex.add_conj, ← Complex.ofReal_pow] at h
  rw [tr, Complex.add_conj, Complex.ofReal_re]
  exact_mod_cast h

private theorem norm_bound (a b : ℤ) {s : ℝ} (hs : s ^ 2 = 3)
    (hne : (a : ℝ) + b * s ≠ 0) :
    1 ≤ |(a : ℝ) + b * s| * |(a : ℝ) - b * s| := by
  have hn : (a : ℝ) - b * s ≠ 0 := by
    intro he
    have hz : (s : ℂ) ^ 2 = 3 := by exact_mod_cast hs
    have he' : (a : ℂ) + (-(b : ℤ) : ℤ) * (s : ℂ) = (0 : ℤ) + (0 : ℤ) * (s : ℂ) := by
      push_cast
      simpa [sub_eq_add_neg] using congrArg Complex.ofReal he
    obtain ⟨rfl, h⟩ := independent hz he'
    simp [neg_eq_zero.mp h] at hne
  have hp : ((a : ℝ) + b * s) * (a - b * s) = ↑(a ^ 2 - 3 * b ^ 2 : ℤ) := by
    push_cast
    linear_combination -(b : ℝ) ^ 2 * hs
  have hm := mul_ne_zero hne hn
  rw [hp, Int.cast_ne_zero] at hm
  rw [← abs_mul, hp, ← Int.cast_abs]
  exact_mod_cast (show 1 ≤ |a ^ 2 - 3 * b ^ 2| from Int.add_one_le_of_lt (abs_pos.mpr hm))

/-- A common multiple of the two period denominators controls every nonzero gap. -/
theorem gap_of_dvd (hu : Allowed (fun i : ℕ ↦ χ i)) (hv : Allowed (fun i : ℕ ↦ ψ i))
    (hH : 0 < H) (hn : 2 ^ N - 1 ∣ H) (hm : 2 ^ M - 1 ∣ H)
    (hne : ¬((∀ i : ℕ, χ i = ψ i) ∨ (∀ i : ℕ, χ i = conj (ψ i)))) :
    1 / (H : ℝ) ^ 2 ≤ |(kernel χ (1 / 2)).re - (kernel ψ (1 / 2)).re| := by
  have hζ := Complex.isPrimitiveRoot_exp 12 (by decide)
  obtain ⟨a, b, hx, ha⟩ := common_coordinates hu hζ hn
  obtain ⟨c, d, hy, hc⟩ := common_coordinates hv hζ hm
  let s := (tr (Complex.exp (2 * Real.pi * Complex.I / 12))).re
  have hs : s ^ 2 = 3 := trace_square hζ
  have hpos : 0 < (H : ℝ) := by exact_mod_cast hH
  have hd : (H : ℝ) * ((kernel χ (1 / 2)).re - (kernel ψ (1 / 2)).re) =
      ↑(a - c) + ↑(b - d) * s := by
    rw [mul_sub, hx, hy]
    push_cast
    dsimp [s]
    ring
  have hne' := sub_ne_zero.mpr (mt (kernel_eq_iff hu hv).mp hne)
  have ho := mul_ne_zero hpos.ne' hne'
  rw [hd] at ho
  have ht := norm_bound (a - c) (b - d) hs ho
  have hb : |↑(a - c) - ↑(b - d) * s| ≤ (H : ℝ) := by
    have h : |a - c| + 2 * |b - d| ≤ (H : ℤ) := by
      simp only [abs_eq_max_neg] at ha hc ⊢
      omega
    have hl : |s| ≤ 2 := by nlinarith [sq_abs s]
    apply (abs_sub _ _).trans
    rw [abs_mul, mul_comm |(↑(b - d) : ℝ)|]
    refine (add_le_add_right (mul_le_mul_of_nonneg_right hl (abs_nonneg _)) _).trans ?_
    exact_mod_cast h
  rw [← hd, abs_mul, abs_of_pos hpos] at ht
  apply (div_le_iff₀ (by positivity : 0 < (H : ℝ) ^ 2)).mpr
  refine ht.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_)
  exact le_of_eq (by ring)
/-- Separation with the least common denominator, including unequal levels. -/
theorem reading_gap (hu : Allowed (fun i : ℕ ↦ χ i)) (hv : Allowed (fun i : ℕ ↦ ψ i))
    (hne : ¬((∀ i : ℕ, χ i = ψ i) ∨ (∀ i : ℕ, χ i = conj (ψ i)))) :
    1 / (Nat.lcm (2 ^ N - 1) (2 ^ M - 1) : ℝ) ^ 2 ≤
      |(kernel χ (1 / 2)).re - (kernel ψ (1 / 2)).re| :=
  gap_of_dvd hu hv (Nat.lcm_pos (period_pos N) (period_pos M))
    (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _) hne

/-- Two candidates fitting a single measurement within half the guaranteed gap
agree on every index, up to one simultaneous conjugation. -/
theorem noisy_recovery (hu : Allowed (fun i : ℕ ↦ χ i)) (hv : Allowed (fun i : ℕ ↦ ψ i))
    {r : ℝ} (hx : |(kernel χ (1 / 2)).re - r| <
      1 / (2 * (Nat.lcm (2 ^ N - 1) (2 ^ M - 1) : ℝ) ^ 2))
    (hy : |(kernel ψ (1 / 2)).re - r| <
      1 / (2 * (Nat.lcm (2 ^ N - 1) (2 ^ M - 1) : ℝ) ^ 2)) :
    (∀ i : ℕ, χ i = ψ i) ∨ (∀ i : ℕ, χ i = conj (ψ i)) := by
  by_contra hne
  have hg := reading_gap hu hv hne
  rw [abs_sub_comm] at hy
  apply hg.not_gt
  refine (abs_sub_le _ r _).trans_lt ((add_lt_add hx hy).trans_le ?_)
  rw [div_mul_eq_div_div_swap]
  exact le_of_eq (by ring)

/-- A single absolute error budget for all pairs of positive levels up to a cap. -/
theorem capped_recovery {B : ℕ} (hn : N ≤ B) (hm : M ≤ B)
    (hu : Allowed (fun i : ℕ ↦ χ i)) (hv : Allowed (fun i : ℕ ↦ ψ i))
    {r : ℝ} (hx : |(kernel χ (1 / 2)).re - r| ≤ 1 / 2 ^ (4 * B + 1))
    (hy : |(kernel ψ (1 / 2)).re - r| ≤ 1 / 2 ^ (4 * B + 1)) :
    (∀ i : ℕ, χ i = ψ i) ∨ (∀ i : ℕ, χ i = conj (ψ i)) := by
  let L := Nat.lcm (2 ^ N - 1) (2 ^ M - 1)
  have hL : 0 < L := Nat.lcm_pos (period_pos N) (period_pos M)
  have hlt : L < 2 ^ (2 * B) := by
    have aux (n : ℕ) (hn : n ≤ B) : 2 ^ n - 1 < 2 ^ B :=
      lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide))
        (Nat.pow_le_pow_right (by decide) hn)
    rw [two_mul, pow_add]
    exact lt_of_le_of_lt (Nat.lcm_le_mul (period_pos N) (period_pos M))
      (Nat.mul_lt_mul_of_lt_of_lt (aux N hn) (aux M hm))
  have hr : (L : ℝ) < 2 ^ (2 * B) := by exact_mod_cast hlt
  have he : 1 / (2 : ℝ) ^ (4 * B + 1) < 1 / (2 * (L : ℝ) ^ 2) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    rw [pow_succ (2 : ℝ) (4 * B), show 4 * B = 2 * B * 2 by omega, pow_mul,
      mul_comm (2 : ℝ)]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hr (by positivity) (by decide)) (by norm_num)
  exact noisy_recovery hu hv (hx.trans_lt he) (hy.trans_lt he)

/-- Passing to the principal character at any divisor fills in missing terms and
maximizes the real part of each remaining coefficient. -/
theorem le_principal_of_dvd (χ : DirichletCharacter ℂ N) (h : M ∣ N) :
    (kernel χ (1 / 2)).re ≤ (kernel (1 : DirichletCharacter ℂ M) (1 / 2)).re := by
  have hz : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  refine hasSum_le ?_ (Complex.hasSum_re (hasSum_kernel χ hz))
    (Complex.hasSum_re (hasSum_kernel (1 : DirichletCharacter ℂ M) hz))
  intro i
  rw [show (1 / 2 : ℂ) ^ (i + 1) = ↑((1 / 2 : ℝ) ^ (i + 1)) by push_cast; rfl,
    Complex.mul_re, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero, mul_zero, sub_zero, sub_zero]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  by_cases hu : IsUnit (↑(i + 1 : ℕ) : ZMod M)
  · rw [MulChar.one_apply hu, Complex.one_re]
    exact (Complex.re_le_norm _).trans (DigitNorm.Digit.mulChar χ _).norm_le_one
  have hv : ¬IsUnit (↑(i + 1 : ℕ) : ZMod N) := by
    rw [ZMod.isUnit_iff_coprime] at hu ⊢
    exact fun hc ↦ hu (hc.of_dvd_right h)
  rw [χ.map_nonunit hv, (1 : DirichletCharacter ℂ M).map_nonunit hu]

/-- The largest prime up to the level cap gives the exact minimum relative to the
level-one reference. Competing rows may take arbitrary character values. -/
theorem prime_reference_min (p B : ℕ) (hp : p.Prime) (hb : p ≤ B)
    (hmax : ∀ q : ℕ, q.Prime → q ≤ B → q ≤ p) :
    IsLeast {x : ℝ | ∃ (n : ℕ) (_ : NeZero n), 1 < n ∧ n ≤ B ∧
      ∃ χ : DirichletCharacter ℂ n, x = (kernel (1 : DirichletCharacter ℂ 1) (1 / 2)).re -
        (kernel χ (1 / 2)).re} (1 / ((2 : ℝ) ^ p - 1)) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨⟨p, inferInstance, hp.one_lt, hb, 1, (prime_gap p hp).symm⟩, ?_⟩
  rintro _ ⟨n, hn, hn', hnp, χ, rfl⟩
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hn'.ne'
  let : NeZero q := ⟨hq.ne_zero⟩
  have hqp := hmax q hq ((Nat.le_of_dvd (NeZero.pos n) hd).trans hnp)
  refine le_trans ?_ (sub_le_sub_left (le_principal_of_dvd χ hd) _)
  rw [prime_gap q hq]
  exact one_div_le_one_div_of_le (sub_pos.mpr (one_lt_pow₀ (by norm_num) hq.ne_zero))
    (sub_le_sub_right (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hqp) _)

open TDCSG.Physics.DoublingTensor

/-- A closed star chain whose exponent is the reciprocal of the prime reference
gap needs exactly this many entries at minimum. -/
theorem prime_chain_min (p : ℕ) [NeZero p] (hp : p.Prime) :
    IsLeast {e : ℕ | ∃ n m, Nonempty (Chain n m) ∧ e = Fintype.card (Edge n) ∧
      1 / (m : ℝ) = (kernel (1 : DirichletCharacter ℂ 1) (1 / 2)).re -
        (kernel (1 : DirichletCharacter ℂ p) (1 / 2)).re} (6 * p - 2) := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k =>
    have hc : 6 * (k + 1) - 2 = Fintype.card (Edge k) := by rw [(sizes k).2]; omega
    rw [prime_gap _ hp, ← cast_period, hc]
    refine ⟨⟨k, _, ⟨doubling k⟩, rfl, rfl⟩, ?_⟩
    rintro _ ⟨n, m, ⟨c⟩, rfl, he⟩
    simp only [one_div, inv_inj, Nat.cast_inj] at he
    subst m
    exact doubling_minimal k c

end TDCSG.Continuation.RealThermal.Half.Twelfth
