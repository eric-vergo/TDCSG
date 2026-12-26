/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSG.CriticalRadius.Five
import TDCSGFigures.Data.Window

/-!
# The exact numbers are the real and complex numbers they stand for

The library `TDCSGFigures` computes with pairs `a + b √5` of rationals (`PILean.Exact.QSqrt5`) and
with integer coefficients of `1, ζ, ζ², ζ³` (`PILean.Exact.Zeta5`), by code that knows no real
numbers. This file gives their values in `ℝ` and `ℂ` and proves that the operations and the
decisions of that code are those of the values.

## Main definitions

* `TDCSGExamples.toReal`: the real number `a + b √5` of an element of `QSqrt5`.
* `TDCSGExamples.toCyc`, `TDCSGExamples.toComplex`: the element of `TDCSG.Five.Cyc` and the complex
  number of an element of `Zeta5`.

## Main statements

* `TDCSGExamples.le_iff`, `TDCSGExamples.lt_iff`: the exact comparisons are those of the reals.
* `TDCSGExamples.toReal_normSq`: `Zeta5.normSq` is the squared absolute value.
* `TDCSGExamples.isqrt_eq_sqrt`: `PILean.Exact.isqrt` is the integer square root `Nat.sqrt`.
* `TDCSGExamples.floor_toReal_of_floorQ`: a floor that `TDCSGFigures.floorQ` decides is the floor
  of the real number.
-/

open PILean.Exact TDCSGFigures
open scoped goldenRatio

namespace TDCSGExamples

/-! ### Numbers of `ℚ(√5)` -/

/-- The real number `a + b √5`. -/
noncomputable def toReal (x : QSqrt5) : ℝ := x.a + x.b * √5

/-- The value of a pair. -/
theorem toReal_mk (a b : ℚ) : toReal ⟨a, b⟩ = a + b * √5 := rfl

/-- The value of a rational. -/
@[simp] theorem toReal_rat (q : ℚ) : toReal (rat q) = q := by
  simp [toReal, rat]

/-- The value of a sum. -/
@[simp] theorem toReal_add (x y : QSqrt5) : toReal (x + y) = toReal x + toReal y := by
  change toReal ⟨x.a + y.a, x.b + y.b⟩ = _
  simp only [toReal]
  push_cast
  ring

/-- The value of a difference. -/
@[simp] theorem toReal_sub (x y : QSqrt5) : toReal (x - y) = toReal x - toReal y := by
  change toReal ⟨x.a - y.a, x.b - y.b⟩ = _
  simp only [toReal]
  push_cast
  ring

/-- The value of a product. -/
@[simp] theorem toReal_mul (x y : QSqrt5) : toReal (x * y) = toReal x * toReal y := by
  change toReal ⟨x.a * y.a + (5 : ℕ) * x.b * y.b, x.a * y.b + x.b * y.a⟩ = _
  have h5 : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  simp only [toReal]
  push_cast
  linear_combination (-(x.b : ℝ) * y.b) * h5

/-- The value of `TDCSGFigures.phi` is the golden ratio. -/
@[simp] theorem toReal_phi : toReal phi = φ := by
  simp only [toReal, phi, Real.goldenRatio]
  push_cast
  ring

/-- The value of `TDCSGFigures.threePlusPhi` is `3 + φ`. -/
@[simp] theorem toReal_threePlusPhi : toReal threePlusPhi = 3 + φ := by
  simp only [toReal, threePlusPhi, Real.goldenRatio]
  push_cast
  ring

/-- The value of the period `L`. -/
@[simp] theorem toReal_period : toReal period = φ - 1 / 2 := by
  simp [period]

/-- The value of the margin `η`. -/
@[simp] theorem toReal_margin (r2 : QSqrt5) :
    toReal (margin r2) = (3 + φ - toReal r2) / 16 := by
  simp only [margin, toReal_mul, toReal_sub, toReal_threePlusPhi, toReal_rat]
  push_cast
  ring

/-- The value of the phase step. -/
@[simp] theorem toReal_slope : toReal slope = 1 + φ / 2 := by
  simp only [slope, toReal_add, toReal_mul, toReal_phi, toReal_rat]
  push_cast
  ring

/-- `QSqrt.nonneg` decides the sign of the real number. -/
theorem nonneg_iff (x : QSqrt5) : QSqrt.nonneg x = true ↔ 0 ≤ toReal x := by
  obtain ⟨a, b⟩ := x
  have h5 : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs : (0 : ℝ) < √5 := Real.sqrt_pos.2 (by norm_num)
  have hsq (c d : ℚ) : (5 : ℕ) * c * c ≤ d * d ↔ ((c : ℝ) * √5) ^ 2 ≤ (d : ℝ) ^ 2 := by
    rw [mul_pow, h5, ← Rat.cast_le (K := ℝ)]
    push_cast
    constructor <;> intro h <;> linarith
  have hsq' (c d : ℚ) : d * d ≤ (5 : ℕ) * c * c ↔ (d : ℝ) ^ 2 ≤ ((c : ℝ) * √5) ^ 2 := by
    rw [mul_pow, h5, ← Rat.cast_le (K := ℝ)]
    push_cast
    constructor <;> intro h <;> linarith
  simp only [QSqrt.nonneg, toReal, ge_iff_le, gt_iff_lt, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs with h₁ h₂ h₃
  · have ha : (0 : ℝ) ≤ a := by exact_mod_cast h₁.1
    have hb : (0 : ℝ) ≤ b := by exact_mod_cast h₁.2
    simp only [true_iff]
    positivity
  · have ha : (a : ℝ) ≤ 0 := by exact_mod_cast h₂.1
    have hb : (b : ℝ) ≤ 0 := by exact_mod_cast h₂.2
    have hb' := mul_nonpos_of_nonpos_of_nonneg hb hs.le
    simp only [Bool.and_eq_true, beq_iff_eq]
    refine ⟨fun h ↦ by simp [h.1, h.2], fun h ↦ ?_⟩
    have ha0 : (a : ℝ) = 0 := by linarith
    have hb0 : (b : ℝ) * √5 = 0 := by linarith
    exact ⟨by exact_mod_cast ha0,
      by exact_mod_cast (mul_eq_zero.1 hb0).resolve_right hs.ne'⟩
  · have ha : (0 : ℝ) < a := by exact_mod_cast h₃
    have hb : (b : ℝ) < 0 := by
      have : b < 0 := lt_of_not_ge fun h ↦ h₁ ⟨h₃.le, h⟩
      exact_mod_cast this
    have hb' := mul_neg_of_neg_of_pos hb hs
    rw [decide_eq_true_eq, hsq, sq_le_sq, abs_of_neg hb', abs_of_pos ha]
    constructor <;> intro h <;> linarith
  · have ha' : a ≤ 0 := not_lt.1 h₃
    have ha : (a : ℝ) ≤ 0 := by exact_mod_cast ha'
    have hb : (0 : ℝ) < b := by
      have : 0 < b := lt_of_not_ge fun h ↦ h₂ ⟨ha', h⟩
      exact_mod_cast this
    have hb' := mul_pos hb hs
    rw [decide_eq_true_eq, hsq', sq_le_sq, abs_of_nonpos ha, abs_of_pos hb']
    constructor <;> intro h <;> linarith

/-- `QSqrt.le` decides `≤` of the real numbers. -/
theorem le_iff (x y : QSqrt5) : QSqrt.le x y = true ↔ toReal x ≤ toReal y := by
  rw [QSqrt.le, nonneg_iff, show QSqrt.sub y x = y - x from rfl, toReal_sub, sub_nonneg]

/-- `QSqrt.lt` decides `<` of the real numbers. -/
theorem lt_iff (x y : QSqrt5) : QSqrt.lt x y = true ↔ toReal x < toReal y := by
  rw [QSqrt.lt, Bool.not_eq_true', ← Bool.not_eq_true, le_iff, not_le]

/-! ### Numbers of `ℤ[ζ₅]` -/

/-- The element of the model `TDCSG.Five.Cyc` of `ℤ[ζ]` with the same coefficients. -/
def toCyc (z : Zeta5) : TDCSG.Five.Cyc := ⟨z.coeff 0, z.coeff 1, z.coeff 2, z.coeff 3⟩

/-- The complex number of an element of `Zeta5`. -/
noncomputable def toComplex (z : Zeta5) : ℂ := (toCyc z).embed

/-- The model of an element given by four coefficients. -/
theorem toCyc_four (a b c d : ℤ) : toCyc ⟨#[a, b, c, d]⟩ = ⟨a, b, c, d⟩ := by
  simp [toCyc, Zeta5.coeff, normalForm_four]

/-- The model of an element in reduced form. -/
theorem toCyc_reduce_five (a b c d e : ℤ) :
    toCyc (Zeta5.reduce #[a, b, c, d, e]) = ⟨a - e, b - e, c - e, d - e⟩ := by
  rw [Zeta5.reduce, normalForm_five, toCyc_four]

/-- The model of a sum. -/
theorem toCyc_add (x y : Zeta5) : toCyc (x + y) = toCyc x + toCyc y := by
  change toCyc (Zeta5.add x y) = _
  rw [show Zeta5.add x y = ⟨#[x.coeff 0 + y.coeff 0, x.coeff 1 + y.coeff 1, x.coeff 2 + y.coeff 2,
    x.coeff 3 + y.coeff 3]⟩ by simp [Zeta5.add, List.range_succ], toCyc_four]
  rfl

/-- The model of a difference. -/
theorem toCyc_sub (x y : Zeta5) : toCyc (x - y) = toCyc x - toCyc y := by
  change toCyc (Zeta5.add x (Zeta5.neg y)) = _
  have h : toCyc (Zeta5.neg y) = ⟨-y.coeff 0, -y.coeff 1, -y.coeff 2, -y.coeff 3⟩ := by
    simp [Zeta5.neg, List.range_succ, toCyc_four]
  rw [show Zeta5.add x (Zeta5.neg y) = x + Zeta5.neg y from rfl, toCyc_add, h]
  simp [TDCSG.Five.Cyc.add_def, TDCSG.Five.Cyc.sub_def, toCyc, sub_eq_add_neg]

/-- The model of a product. -/
theorem toCyc_mul (x y : Zeta5) : toCyc (x * y) = (toCyc x).mul (toCyc y) := by
  change toCyc (Zeta5.mul x y) = _
  simp only [Zeta5.mul, Zeta5.reduce, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.map_toArray, List.map_cons, List.map_nil, List.foldl_cons,
    List.foldl_nil]
  simp only [normalForm_seven, toCyc_four]
  ext <;>
  · simp [TDCSG.Five.Cyc.mul, TDCSG.Five.Cyc.add_def, TDCSG.Five.Cyc.smul_def,
      TDCSG.Five.Cyc.mulZeta, toCyc]
    ring

/-- The model of the conjugate. -/
theorem toCyc_conj (x : Zeta5) : toCyc x.conj = (toCyc x).conj := by
  rw [Zeta5.conj, toCyc_reduce_five]
  ext <;> simp [TDCSG.Five.Cyc.conj, toCyc]

/-- The value of a sum. -/
@[simp] theorem toComplex_add (x y : Zeta5) : toComplex (x + y) = toComplex x + toComplex y := by
  rw [toComplex, toCyc_add, TDCSG.Five.Cyc.embed_add, toComplex, toComplex]

/-- The value of a difference. -/
@[simp] theorem toComplex_sub (x y : Zeta5) : toComplex (x - y) = toComplex x - toComplex y := by
  rw [toComplex, toCyc_sub, TDCSG.Five.Cyc.embed_sub, toComplex, toComplex]

/-- The value of a product. -/
@[simp] theorem toComplex_mul (x y : Zeta5) : toComplex (x * y) = toComplex x * toComplex y := by
  rw [toComplex, toCyc_mul, TDCSG.Five.Cyc.embed_mul, toComplex, toComplex]

/-- The value of an integer. -/
@[simp] theorem toComplex_ofInt (n : ℤ) : toComplex (Zeta5.ofInt n) = n := by
  rw [toComplex, Zeta5.ofInt, toCyc_four]
  simp [TDCSG.Five.Cyc.embed]

/-- The value of `ζʲ`. -/
@[simp] theorem toComplex_zeta (j : ℕ) :
    toComplex (zeta j) = TDCSG.Five.zeta ^ j := by
  rw [← TDCSG.Five.zeta_pow_mod, zeta, Zeta5.pow]
  have hj : j % 5 < 5 := Nat.mod_lt _ (by norm_num)
  generalize j % 5 = k at hj
  interval_cases k <;> simp only [toComplex, toCyc_four, TDCSG.Five.Cyc.embed] <;> push_cast
  · ring
  · ring
  · ring
  · ring
  · linear_combination -TDCSG.Five.one_add_zeta_add

/-- The value of `Zeta5.realPart` is the real part. -/
theorem toReal_realPart (z : Zeta5) : toReal z.realPart = (toComplex z).re := by
  simp only [toReal, Zeta5.realPart, toComplex, TDCSG.Five.Cyc.embed, toCyc, Complex.add_re,
    Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero,
    TDCSG.Five.re_zeta, TDCSG.Five.re_zeta_sq, TDCSG.Five.re_zeta_pow_three, Real.goldenRatio]
  push_cast
  ring

/-- The value of `Zeta5.normSq` is the squared absolute value. -/
theorem toReal_normSq (z : Zeta5) : toReal z.normSq = ‖toComplex z‖ ^ 2 := by
  have hc : toComplex z.conj = (starRingEnd ℂ) (toComplex z) := by
    rw [toComplex, toCyc_conj, TDCSG.Five.Cyc.embed_conj, toComplex]
  rw [Zeta5.normSq, toReal_realPart, show z.mul z.conj = z * z.conj from rfl, toComplex_mul, hc,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- `Zeta5` equality, decided on normal forms, gives equal numbers. -/
theorem toComplex_eq_of_beq {x y : Zeta5} (h : (x == y) = true) : toComplex x = toComplex y := by
  have h' : Zeta5.normalForm x.c = Zeta5.normalForm y.c := by
    change (Zeta5.normalForm x.c == Zeta5.normalForm y.c) = true at h
    exact eq_of_beq h
  simp only [toComplex, toCyc, Zeta5.coeff, h']

/-! ### Integer square roots and floors -/

/-- Newton's iteration from above reaches the integer square root: a start less than `2ᵏ` above it
needs at most `k` steps. -/
private theorem forIn_newton {n : ℕ} (hn : 0 < n) (l : List ℕ) (x : ℕ) (hx : n.sqrt ≤ x)
    (hl : x < n.sqrt + 2 ^ l.length) :
    (forIn l x fun _ s ↦ if (s + n / s) / 2 ≥ s then (pure (ForInStep.done s) : Id _)
      else pure (ForInStep.yield ((s + n / s) / 2))) = pure n.sqrt := by
  induction l generalizing x with
  | nil =>
    obtain rfl : x = n.sqrt := by
      rw [List.length_nil, pow_zero] at hl
      omega
    rfl
  | cons _ l ih =>
    have hs : 0 < n.sqrt := Nat.sqrt_pos.2 hn
    have hx0 : 0 < x := hs.trans_le hx
    have hge : 2 * n.sqrt ≤ x + n / x := by
      have : 2 * n.sqrt - x ≤ n / x := by
        rw [Nat.le_div_iff_mul_le hx0]
        refine le_trans ?_ (Nat.sqrt_le n)
        rcases le_total (2 * n.sqrt) x with h | h
        · simp [Nat.sub_eq_zero_of_le h]
        · zify [h]
          nlinarith [sq_nonneg ((n.sqrt : ℤ) - x)]
      omega
    rw [List.forIn_cons]
    split_ifs with hstop
    · have hle : x ≤ n / x := by omega
      have : x ≤ n.sqrt := Nat.le_sqrt.2 ((Nat.le_div_iff_mul_le hx0).1 hle)
      rw [le_antisymm hx this]
      rfl
    · have hlt : n / x ≤ n.sqrt := by
        have hx' : n.sqrt < x := lt_of_le_of_ne hx fun h ↦ hstop (by omega)
        rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hx0]
        exact (Nat.lt_succ_sqrt n).trans_le (Nat.mul_le_mul_left _ hx')
      rw [pure_bind]
      refine ih _ (by omega) ?_
      rw [List.length_cons, pow_succ] at hl
      omega

/-- `PILean.Exact.isqrt` is the integer square root. -/
theorem isqrt_eq_sqrt (n : ℕ) : isqrt n = n.sqrt := by
  unfold isqrt
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  split_ifs with h
  · interval_cases n <;> simp
  · have hn : n ≠ 0 := by omega
    have hlog : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
    have hstart : n.sqrt ≤ 2 ^ ((n.log2 + 1 + 1) / 2) := by
      rw [← Nat.lt_succ_iff, Nat.sqrt_lt]
      calc n < 2 ^ (n.log2 + 1) := hlog
        _ ≤ 2 ^ ((n.log2 + 1 + 1) / 2 + (n.log2 + 1 + 1) / 2) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 ^ ((n.log2 + 1 + 1) / 2) * 2 ^ ((n.log2 + 1 + 1) / 2) := pow_add _ _ _
        _ ≤ _ := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    rw [forIn_newton (by omega) _ _ hstart]
    · have h₁ : ¬n.sqrt * n.sqrt > n := (Nat.sqrt_le n).not_gt
      have h₂ : ¬(n.sqrt + 1) * (n.sqrt + 1) ≤ n := (Nat.lt_succ_sqrt n).not_ge
      simp [List.range'_succ, h₁, h₂]
    · refine lt_of_lt_of_le ?_ (Nat.le_add_left _ _)
      refine Nat.pow_lt_pow_right (by norm_num) ?_
      simp
      omega

/-- The ball `sqrtBall q k` holds `√q`. -/
theorem sqrtBall_spec {q : ℚ} (hq : 0 < q) (k : ℕ) :
    (((sqrtBall q k).lo : ℚ) : ℝ) ≤ √q ∧ √q ≤ (((sqrtBall q k).hi : ℚ) : ℝ) := by
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  have hD : (0 : ℝ) < 2 ^ k * q.den := by positivity
  set N := q.num.toNat * q.den * 4 ^ k with hN
  have hnum : ((q.num.toNat : ℕ) : ℝ) = q * q.den := by
    have h1 : ((q.num.toNat : ℤ) : ℚ) = q * q.den := by
      rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 hq.le), Rat.mul_den_eq_num]
    exact_mod_cast h1
  have hroot : √(N : ℝ) = √q * (2 ^ k * q.den) := by
    rw [← Real.sqrt_sq hD.le, ← Real.sqrt_mul (by exact_mod_cast hq.le), hN]
    congr 1
    push_cast
    rw [hnum, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    ring
  have hlo := Real.nat_sqrt_le_real_sqrt (a := N)
  have hhi := Real.real_sqrt_le_nat_sqrt_succ (a := N)
  rw [hroot] at hlo hhi
  rw [sqrtBall, ite_eq_right hq.not_ge]
  simp only [RatBall.ofBounds, RatBall.lo, RatBall.hi, ← hN, isqrt_eq_sqrt]
  constructor
  · refine le_trans (le_of_eq ?_) ((div_le_iff₀ hD).2 hlo)
    push_cast
    ring
  · refine le_trans ((le_div_iff₀ hD).2 hhi) (le_of_eq ?_)
    push_cast
    ring

/-- The ball `QSqrt.ball x k` holds the real number of `x`. -/
theorem ball_spec (x : QSqrt5) (k : ℕ) :
    (((x.ball k).lo : ℚ) : ℝ) ≤ toReal x ∧ toReal x ≤ (((x.ball k).hi : ℚ) : ℝ) := by
  have h := sqrtBall_spec (q := ((5 : ℕ) : ℚ)) (by norm_num) (k + bitsAbove x.b + 1)
  simp only [QSqrt.ball, RatBall.add, RatBall.smul, RatBall.lo, RatBall.hi, toReal] at h ⊢
  generalize sqrtBall _ _ = B at h ⊢
  push_cast at h ⊢
  split_ifs with hb
  · have hb' : (x.b : ℝ) < 0 := by exact_mod_cast hb
    push_cast
    constructor <;> nlinarith [h.1, h.2]
  · have hb' : (0 : ℝ) ≤ x.b := by exact_mod_cast not_lt.1 hb
    constructor <;> nlinarith [h.1, h.2]

/-- A floor that `TDCSGFigures.floorQ` decides is the floor of the real number. -/
theorem floor_toReal_of_floorQ {t : QSqrt5} {k : ℤ} (h : floorQ t = some k) :
    ⌊toReal t⌋ = k := by
  have hfl (q : ℚ) : q.floor = ⌊(q : ℝ)⌋ := (Rat.floor_cast q).symm
  have key (m : ℕ) (hm : (t.ball m).lo.floor = (t.ball m).hi.floor) :
      ⌊toReal t⌋ = (t.ball m).lo.floor := by
    obtain ⟨h₁, h₂⟩ := ball_spec t m
    refine le_antisymm ?_ ?_
    · rw [hm, hfl]
      exact Int.floor_mono h₂
    · rw [hfl]
      exact Int.floor_mono h₁
  have loop (l : List ℕ) :
      (Id.run <| forIn l ((none, ()) : Option (Option ℤ) × Unit) fun m _ ↦
        if ((t.ball m).lo.floor == (t.ball m).hi.floor) = true then
          pure (ForInStep.done (some (some (t.ball m).lo.floor), ()))
        else pure (ForInStep.yield (none, ()))).1 = some (some k) → ⌊toReal t⌋ = k := by
    induction l with
    | nil => simp
    | cons m l ih =>
      rw [List.forIn_cons]
      split_ifs with hm
      · intro hk
        have hk' : (t.ball m).lo.floor = k := by simpa using hk
        rw [key m (by simpa using hm), hk']
      · simpa using ih
  unfold floorQ at h
  by_cases hb : t.b = 0
  · have hk : t.a.floor = k := by simpa [hb] using h
    rw [← hk, hfl]
    simp [toReal, hb]
  · refine loop [64, 128, 256, 512, 1024, 2048, 4096] ?_
    simp only [beq_iff_eq, hb, ↓reduceIte] at h ⊢
    simp only [Id.run_bind] at h
    split at h
    · next heq => simp_all
    · simp at h

end TDCSGExamples
