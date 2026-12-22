/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data

/-!
# The window test in integers

The window test `TDCSGFigures.inWindow` computes in `ℤ[ζ₅]` and `ℚ(√5)`. For a rational squared
radius it is one comparison of integers (`windowTest`), which the kernel evaluates much faster:
with `c₀ + c₁ ζ + c₂ ζ² + c₃ ζ³` the number `q P(n) - p` for the window centre `p/q`,

`2 |q P(n) - p|² = 2 ∑ cᵢ² - T₁ - T₂ + (T₁ - T₂) √5`,

where `T₁ = c₀c₁ + c₁c₂ + c₂c₃` and `T₂ = c₀c₂ + c₁c₃ + c₀c₃`. The searches of
`TDCSGFigures.Data.RunningExamples` are evaluated with it.

## Main statements

* `inWindow_rat`: `windowTest` is `inWindow` for a rational squared radius.
-/

namespace TDCSGFigures

open PILean.Exact

/-- Four coefficients are in normal form. -/
theorem normalForm_four (a b c d : Int) : Zeta5.normalForm #[a, b, c, d] = #[a, b, c, d] := by
  simp [Zeta5.normalForm, Std.Legacy.Range.forIn_eq_forIn_range', List.range'_succ]

/-- The normal form of five coefficients. -/
theorem normalForm_five (a b c d e : Int) :
    Zeta5.normalForm #[a, b, c, d, e] = #[a - e, b - e, c - e, d - e] := by
  simp [Zeta5.normalForm, Std.Legacy.Range.forIn_eq_forIn_range', List.range'_succ]

/-- The normal form of seven coefficients. -/
theorem normalForm_seven (a b c d e f g : Int) :
    Zeta5.normalForm #[a, b, c, d, e, f, g] = #[a + f - e, b + g - e, c - e, d - e] := by
  simp [Zeta5.normalForm, Std.Legacy.Range.forIn_eq_forIn_range', List.range'_succ]

/-- Whether `u + v √5 ≥ 0`, for integers. -/
def nonnegInt (u v : Int) : Bool :=
  if 0 ≤ u && 0 ≤ v then true
  else if u ≤ 0 && v ≤ 0 then u == 0 && v == 0
  else if 0 < u then 5 * v * v ≤ u * u
  else u * u ≤ 5 * v * v

/-- The window test for the squared radius `rn / rd` and the window centre `p / q`, in integers. -/
def windowTest (rn rd p q : Int) (n : Label) : Bool :=
  match n with
  | ⟨[a, b, c, d, e]⟩ =>
    let c0 := q * (a - e) - p
    let c1 := q * (b - e)
    let c2 := q * (c - e)
    let c3 := q * (d - e)
    let t1 := c0 * c1 + c1 * c2 + c2 * c3
    let t2 := c0 * c2 + c1 * c3 + c0 * c3
    nonnegInt (rn * (q * q) - 2 * rd * (2 * (c0 * c0 + c1 * c1 + c2 * c2 + c3 * c3) - t1 - t2))
      (2 * rd * (t2 - t1))
  | _ => inWindow (rat ((rn : Rat) / rd)) ((p : Rat) / q) n

/-- `nonnegInt` decides the sign of `(u + v √5) / k` for `k > 0`. -/
theorem nonneg_eq_nonnegInt {x : QSqrt5} {k u v : Int} (hk : 0 < k) (ha : x.a * k = u)
    (hb : x.b * k = v) : QSqrt.nonneg x = nonnegInt u v := by
  have hk' : (0 : Rat) < k := Rat.intCast_lt_intCast.2 hk
  have hkk : (0 : Rat) < k * k := Rat.mul_pos hk' hk'
  have le (y z : Rat) (m n : Int) (hy : y * k = m) (hz : z * k = n) : y ≤ z ↔ m ≤ n := by
    rw [← Rat.not_lt, ← Rat.mul_lt_mul_right hk', hy, hz, Rat.intCast_lt_intCast, Int.not_lt]
  have le₂ (y z : Rat) (m n : Int) (hy : y * (k * k) = m) (hz : z * (k * k) = n) :
      y ≤ z ↔ m ≤ n := by
    rw [← Rat.not_lt, ← Rat.mul_lt_mul_right hkk, hy, hz, Rat.intCast_lt_intCast, Int.not_lt]
  have h₀ : (0 : Rat) * k = (0 : Int) := by simp
  have h5 : ((5 : Nat) : Rat) * x.b * x.b * (k * k) = ((5 * v * v : Int) : Rat) := by
    simp only [Rat.intCast_mul, ← hb]
    grind
  have haa : x.a * x.a * (k * k) = ((u * u : Int) : Rat) := by
    simp only [Rat.intCast_mul, ← ha]
    grind
  have e₁ := le 0 x.a 0 u h₀ ha
  have e₂ := le 0 x.b 0 v h₀ hb
  have e₃ := le x.a 0 u 0 ha h₀
  have e₄ := le x.b 0 v 0 hb h₀
  have e₅ := le₂ _ _ _ _ h5 haa
  have e₆ := le₂ _ _ _ _ haa h5
  have e₇ : (0 < x.a) ↔ 0 < u := by rw [← Rat.not_le, e₃, Int.not_le]
  have z₁ : x.a = 0 ↔ u = 0 := by
    rw [← Rat.intCast_inj, ← ha]
    simp [Rat.mul_eq_zero, Rat.ne_of_gt hk']
  have z₂ : x.b = 0 ↔ v = 0 := by
    rw [← Rat.intCast_inj, ← hb]
    simp [Rat.mul_eq_zero, Rat.ne_of_gt hk']
  simp only [QSqrt.nonneg, nonnegInt, ge_iff_le, gt_iff_lt, e₁, e₂, e₃, e₄, e₅, e₆, e₇]
  congr 2
  rw [Bool.eq_iff_iff]
  simp [z₁, z₂]

/-- `2 |z|² = 2 ∑ cᵢ² - T₁ - T₂ + (T₁ - T₂) √5` for `z = c₀ + c₁ ζ + c₂ ζ² + c₃ ζ³`. -/
theorem normSq_four (c0 c1 c2 c3 : Int) :
    Zeta5.normSq ⟨#[c0, c1, c2, c3]⟩ =
      ⟨((2 * (c0 * c0 + c1 * c1 + c2 * c2 + c3 * c3) - (c0 * c1 + c1 * c2 + c2 * c3) -
          (c0 * c2 + c1 * c3 + c0 * c3) : Int) : Rat) / 2,
        ((c0 * c1 + c1 * c2 + c2 * c3 - (c0 * c2 + c1 * c3 + c0 * c3) : Int) : Rat) / 2⟩ := by
  have hc : Zeta5.conj ⟨#[c0, c1, c2, c3]⟩ = ⟨#[c0 - c1, -c1, c3 - c1, c2 - c1]⟩ := by
    simp [Zeta5.conj, Zeta5.reduce, Zeta5.coeff, normalForm_four, normalForm_five]
  rw [Zeta5.normSq, hc]
  simp only [Zeta5.mul, Zeta5.reduce, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.map_toArray, List.map_cons, List.map_nil, List.foldl_cons,
    List.foldl_nil]
  simp only [normalForm_seven, Zeta5.realPart, Zeta5.coeff, normalForm_four]
  simp only [QSqrt.mk.injEq]
  simp
  constructor <;> grind

/-- For a rational squared radius the window test is `windowTest`. -/
theorem inWindow_rat (rn : Int) {rd : Int} (hrd : 0 < rd) (x : Rat) (n : Label) :
    inWindow (rat ((rn : Rat) / rd)) x n = windowTest rn rd x.num x.den n := by
  unfold windowTest
  split
  · next a b c d e =>
    have hrd' : (rd : Rat) ≠ 0 := Rat.ne_of_gt (Rat.intCast_lt_intCast.2 hrd)
    have hw : Zeta5.ofInt x.den * proj #[a, b, c, d, e] - Zeta5.ofInt x.num =
        ⟨#[x.den * (a - e) - x.num, x.den * (b - e), x.den * (c - e), x.den * (d - e)]⟩ := by
      change Zeta5.sub (Zeta5.mul _ _) _ = _
      simp only [Zeta5.mul, Zeta5.sub, Zeta5.add, Zeta5.neg, Zeta5.reduce, proj, List.range_succ,
        List.range_zero, List.nil_append, List.cons_append, List.map_toArray, List.map_cons,
        List.map_nil, List.foldl_cons, List.foldl_nil, normalForm_five, Zeta5.ofInt, Zeta5.coeff,
        normalForm_four]
      simp [normalForm_seven, normalForm_four, Int.sub_eq_add_neg]
    refine (?_ : QSqrt.nonneg (QSqrt.sub _ (Zeta5.normSq _)) = _)
    rw [hw, normSq_four]
    refine nonneg_eq_nonnegInt (k := 4 * rd) (by omega) ?_ ?_
    · change ((rn : Rat) / rd * _ + _ * _ * _ - _) * _ = _
      simp only [rat, Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_add]
      grind
    · change ((rn : Rat) / rd * _ + _ * _ - _) * _ = _
      simp only [rat, Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_add]
      grind
  · congr 1
    rw [← Rat.divInt_eq_div]
    simp

end TDCSGFigures
