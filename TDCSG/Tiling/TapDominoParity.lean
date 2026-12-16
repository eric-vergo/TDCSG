/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.TapDominoCuts

/-! # Parity of the interior quotient sequence -/

@[expose] public section

namespace TDCSG.Tiling.TapDomino

variable {m p q k x : ℕ}

private theorem strict (hc : p.Coprime q) (hk : 0 < k) (hkp : k < p) :
    k * q / p * p < k * q := by
  apply lt_of_le_of_ne (Nat.div_mul_le_self _ _)
  intro h
  have hd := hc.dvd_of_dvd_mul_right (show p ∣ k * q from ⟨k * q / p, by rw [mul_comm p, h]⟩)
  exact (not_le.mpr hkp) (Nat.le_of_dvd hk hd)

/-- Away from the last time, the true positions correspond to the interior quotients. -/
theorem hit_iff (hp : 0 < p) (hc : p.Coprime q) (hx : x + 1 < q) :
    q ≤ x * p % q + p ↔ ∃ k, 0 < k ∧ k < p ∧ k * q / p = x := by
  have hq : 0 < q := by omega
  have hd := Nat.mod_add_div (x * p) q
  have hl := Nat.mod_lt (x * p) hq
  rw [mul_comm q] at hd
  constructor
  · intro h
    let k := x * p / q + 1
    have hk : x * p < k * q := by dsimp [k]; rw [Nat.succ_mul]; omega
    have hk' : k * q ≤ (x + 1) * p := by dsimp [k]; rw [Nat.succ_mul, Nat.succ_mul]; omega
    have hkp : k < p := Nat.lt_of_mul_lt_mul_right
      (hk'.trans_lt (by rw [mul_comm p]; exact Nat.mul_lt_mul_of_pos_right hx hp))
    have hne : k * q ≠ (x + 1) * p := by
      intro he
      have hdvd := hc.dvd_of_dvd_mul_right (show p ∣ k * q from
        ⟨x + 1, by rw [mul_comm p, he]⟩)
      exact (not_le.mpr hkp) (Nat.le_of_dvd (Nat.succ_pos _) hdvd)
    exact ⟨k, Nat.succ_pos _, hkp, Nat.div_eq_of_lt_le hk.le (lt_of_le_of_ne hk' hne)⟩
  · rintro ⟨k, hk, hkp, rfl⟩
    have hu := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (k * q / p))
    have h₁ := strict hc hk hkp
    have h₂ := (Nat.div_lt_iff_lt_mul hq).mpr h₁
    have h₃ := Nat.mul_le_mul_right q (show k * q / p * p / q + 1 ≤ k by omega)
    rw [Nat.succ_mul] at h₃ hu
    omega

/-- Complementary indices give quotients of the same parity at an odd denominator. -/
theorem complementary (hc : p.Coprime q) (hk : 0 < k) (hkp : k < p) :
    k * q / p + (p - k) * q / p + 1 = q := by
  have h₁ := strict hc hk hkp
  have h₂ := strict hc (by omega : 0 < p - k) (by omega)
  have hp : 0 < p := by omega
  have h₃ := Nat.lt_div_mul_add (a := k * q) hp
  have h₄ := Nat.lt_div_mul_add (a := (p - k) * q) hp
  have he : k * q + (p - k) * q = q * p := by rw [← add_mul, Nat.add_sub_of_le hkp.le, mul_comm]
  have ha := Nat.lt_of_mul_lt_mul_right (show
      (k * q / p + (p - k) * q / p) * p < q * p by rw [add_mul]; omega)
  have hb := Nat.lt_of_mul_lt_mul_right (show
      q * p < (k * q / p + (p - k) * q / p + 2) * p by rw [add_mul, add_mul, two_mul]; omega)
  omega

/-- Constant parity makes the quotient increments constant. -/
theorem parity_dvd (hp : 1 < p) (hc : p.Coprime (2 * m + 1)) {r : ℕ} (hr : r < 2)
    (h : ∀ k, 0 < k → k < p → k * (2 * m + 1) / p % 2 = r) : p ∣ m + r := by
  let q := 2 * m + 1
  have h₁ : q / p % 2 = r := by simpa [q] using h 1 (by decide) hp
  have hg (k : ℕ) (hk : 0 < k) (hkp : k < p) :
      k * q / p + r = k * (q / p + r) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hz : k = 0
      · simp [hz]
      have h₂ : k * q / p % 2 = r := h k (by omega) (by omega)
      have h₃ : (k + 1) * q / p % 2 = r := h _ hk hkp
      specialize ih (by omega) (by omega)
      rw [Nat.succ_mul, Nat.add_div (by omega)] at h₃
      rw [Nat.succ_mul, Nat.add_div (by omega), Nat.succ_mul]
      split <;> split at h₃ <;> omega
  have h₂ := hg (p - 1) (by omega) (by omega)
  have he : q / p + (p - 1) * q / p + 1 = q := by
    simpa [q] using complementary hc (by decide : 0 < 1) hp
  have ha : q / p + r = 2 * ((q / p + r) / 2) := by omega
  have hb : p * (q / p + r) = 2 * m + 2 * r := by
    have ht := congrArg (· * (q / p + r)) (Nat.sub_add_cancel (by omega : 1 ≤ p))
    rw [Nat.succ_mul] at ht
    unfold q at *
    omega
  refine ⟨(q / p + r) / 2, ?_⟩
  rw [ha, ← mul_assoc, mul_comm p, mul_assoc] at hb
  omega

end TDCSG.Tiling.TapDomino
