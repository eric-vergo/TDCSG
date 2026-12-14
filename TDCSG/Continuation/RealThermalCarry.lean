/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.RealThermalBasic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Carries at a reduced rational zero

The two endpoints give integrality after multiplication by powers of the numerator
and denominator respectively. Bézout then gives integrality without a multiplier.
-/

@[expose] public section

open ComplexConjugate

namespace TDCSG.Continuation.RealThermal

open DigitNorm RationalRow

noncomputable section

variable {a b n : ℕ} {d c : ℕ → ℂ}

/-- The coefficient bounds hold simultaneously in all field embeddings. -/
structure Bounds (d : ℕ → ℂ) : Prop where
  integral : ∀ i, IsIntegral ℤ (d i)
  real : ∀ (σ : ℂ →+* ℂ) i, conj (σ (d i)) = σ (d i)
  norm : ∀ (σ : ℂ →+* ℂ) i, ‖σ (d i)‖ ≤ 4

/-- Forward recurrence with both endpoints zero, using zero-based coefficients. -/
structure Carry (d c : ℕ → ℂ) (a b n : ℕ) : Prop where
  start : c 0 = 0
  stop : c n = 0
  step : ∀ i < n, d i = b * c i - a * c (i + 1)

/-- At any rational zero the carries exist. The final condition follows by telescoping. -/
theorem exists_carry (ha : 0 < a) (hb : 0 < b) (h : block d ((a : ℂ) / b) n = 0) :
    ∃ c, Carry d c a b n := by
  let c : ℕ → ℂ := Nat.rec 0 fun i z ↦ (b * z - d i) / a
  have ha' : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb' : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have step (i : ℕ) : d i = b * c i - a * c (i + 1) := by
    change _ = _ - a * ((b * c i - d i) / a)
    rw [mul_div_cancel₀ _ ha']; ring
  refine ⟨c, rfl, ?_, fun i _ ↦ step i⟩
  have partialSum (i : ℕ) : block d ((a : ℂ) / b) i = -b * c i * ((a : ℂ) / b) ^ i := by
    induction i with
    | zero => simp [block, show c 0 = 0 from rfl]
    | succ i ih =>
      rw [block_succ, ih, step i, pow_succ]
      field_simp
      ring
  rw [partialSum] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
    (pow_ne_zero _ (div_ne_zero ha' hb')))).resolve_left (neg_ne_zero.mpr hb')

/-- Two coprime integral multipliers can be removed simultaneously. -/
theorem bezout {x : ℂ} (hab : a.Coprime b) (h : IsIntegral ℤ ((a : ℂ) * x))
    (h' : IsIntegral ℤ ((b : ℂ) * x)) : IsIntegral ℤ x := by
  obtain ⟨u, v, huv⟩ := hab.isCoprime
  have he : (u : ℂ) * a + v * b = 1 := by exact_mod_cast huv
  have eq : x = (u : ℂ) * (a * x) + v * (b * x) := by linear_combination -x * he
  exact eq.symm ▸ ((isIntegral_intCast u).mul h).add ((isIntegral_intCast v).mul h')

private theorem scaled (h : Carry d c a b n) (hi : ∀ i, IsIntegral ℤ (d i))
    (i : ℕ) (him : i ≤ n) : IsIntegral ℤ ((a : ℂ) ^ i * c i) := by
  induction i with
  | zero => simpa [h.start] using (isIntegral_zero : IsIntegral ℤ (0 : ℂ))
  | succ i ih =>
    rw [show (a : ℂ) ^ (i + 1) * c (i + 1) =
        b * (a ^ i * c i) - (a : ℂ) ^ i * d i by rw [h.step i him]; ring]
    exact ((isIntegral_natCast b).mul (ih (by omega))).sub
      (((isIntegral_natCast a).pow i).mul (hi i))

/-- Clearing the recurrence from both endpoints gives integral carries. -/
theorem Carry.integral (h : Carry d c a b n) (hd : Bounds d) (hab : a.Coprime b)
    (i : ℕ) (him : i ≤ n) : IsIntegral ℤ (c i) := by
  have hr : Carry (fun j ↦ -d (n - 1 - j)) (fun j ↦ c (n - j)) b a n := by
    refine ⟨by simpa using h.stop, by simp [h.start], fun j hj ↦ ?_⟩
    rw [h.step _ (by omega), show n - 1 - j + 1 = n - j by omega,
      show n - (j + 1) = n - 1 - j by omega]
    ring
  have hi := scaled hr (fun _ ↦ (hd.integral _).neg) (n - i) (by omega)
  rw [show n - (n - i) = i by omega] at hi
  apply bezout ((hab.pow_left i).pow_right (n - i))
  · rw [Nat.cast_pow]; exact scaled h hd.integral i him
  · rw [Nat.cast_pow]; exact hi

/-- The forward recurrence keeps all conjugates real. -/
theorem Carry.real (h : Carry d c a b n) (hd : Bounds d) (ha : 0 < a)
    (σ : ℂ →+* ℂ) (i : ℕ) (hi : i ≤ n) : conj (σ (c i)) = σ (c i) := by
  induction i with
  | zero => simp [h.start]
  | succ i ih =>
    have he := hd.real σ i
    rw [h.step i hi] at he
    simp only [map_sub, map_mul, map_natCast, ih (by omega)] at he
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr ha.ne' : (a : ℂ) ≠ 0)
      (sub_right_inj.mp he)

/-- The reverse recurrence bounds the carries uniformly in every embedding. -/
theorem Carry.norm (h : Carry d c a b n) (hd : Bounds d) (hab : a < b)
    (σ : ℂ →+* ℂ) (i : ℕ) (hi : i ≤ n) : ((b : ℝ) - a) * ‖σ (c i)‖ ≤ 4 := by
  induction hi using Nat.decreasingInduction with
  | self => simp [h.stop]
  | of_succ i hi ih =>
    have he : (b : ℝ) * ‖σ (c i)‖ ≤ 4 + a * ‖σ (c (i + 1))‖ := by
      have eq : b * c i = d i + a * c (i + 1) := by rw [h.step i hi]; ring
      have hn := norm_add_le (σ (d i)) (σ (a * c (i + 1)))
      rw [← map_add, ← eq, map_mul, map_mul, norm_mul, norm_mul, map_natCast, map_natCast,
        Complex.norm_natCast, Complex.norm_natCast] at hn
      linarith [hd.norm σ i]
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    apply le_of_mul_le_mul_left _ (by exact_mod_cast (show 0 < b by omega) : (0 : ℝ) < b)
    linear_combination ((b : ℝ) - a) * he + (a : ℝ) * ih

/-- A base-four carry at an integral digit difference is zero or a sign. -/
theorem Carry.trit (h : Carry d c 1 4 n) (hd : Bounds d) (i : ℕ) (hi : i ≤ n) :
    c i = 0 ∨ c i = 1 ∨ c i = -1 := by
  apply RealThermal.trit (h.integral hd (by decide) i hi) (fun σ ↦ h.real hd (by decide) σ i hi)
  intro σ
  have hn := h.norm hd (by decide) σ i hi
  norm_num at hn
  linarith

end

end TDCSG.Continuation.RealThermal
