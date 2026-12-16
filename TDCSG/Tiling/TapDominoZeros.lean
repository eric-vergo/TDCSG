/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.TapDominoParity

/-! # All-zero cut words and divisibility at odd denominators -/

@[expose] public section

namespace TDCSG.Tiling.TapDomino

variable {m p d : ℕ}

/-- The tap cut of column i reads the zero word. -/
def ZeroAt (p : ℕ) (i : Fin m) : Prop :=
  cutWord p (2 * m + 1) (i, 0) = fun _ ↦ false

private theorem zero_iff (hp : 0 < p) (hc : p.Coprime (2 * m + 1)) (i : Fin m) :
    ZeroAt p i ↔ ∀ k, 0 < k → k < p →
      let x := k * (2 * m + 1) / p
      (x % 2 = 0 → 2 * m ≤ 2 * i.val + x) ∧ (x % 2 = 1 → 2 * i.val + x < 2 * m + 1) := by
  let q := 2 * m + 1
  let offset (j : Fin m) := if i.val ≤ j.val then 2 * j.val - 2 * i.val
    else q - 2 * i.val + 2 * j.val
  have he (j) : cutWord p q (i, 0) j = true ↔
      ∃ k, 0 < k ∧ k < p ∧ k * q / p = offset j := by
    have hx : offset j + 1 < q := by unfold offset q; split <;> omega
    rw [← hit_iff hp hc hx, cutWord, ArcGrid.gridBit, decide_eq_true_eq, ← add_mul]
    by_cases h : i.val ≤ j.val
    · rw [show q - loc (i, 0) + 2 * j.val = offset j + q by
        simp only [offset, h, loc, q, ite_true, Fin.val_zero, add_zero]; omega,
        add_mul, Nat.add_mul_mod_self_left]
    · simp only [offset, h, loc, q, ite_false, Fin.val_zero, add_zero]
  constructor
  · intro hz k hk hkp
    let x := k * q / p
    have hn (j) : x ≠ offset j := by
      intro h
      have ht := (he j).mpr ⟨k, hk, hkp, h⟩
      exact Bool.false_ne_true ((congrFun hz j).symm.trans ht)
    change (x % 2 = 0 → 2 * m ≤ 2 * i.val + x) ∧ (x % 2 = 1 → 2 * i.val + x < 2 * m + 1)
    have hx₀ : 0 ≤ x := Nat.zero_le _
    constructor
    · intro h
      by_contra! hl
      apply hn ⟨i.val + x / 2, by omega⟩
      unfold offset
      dsimp
      split <;> omega
    · intro h
      by_contra! hl
      have hx := complementary hc hk hkp
      change x + _ + 1 = 2 * m + 1 at hx
      have hxle : x ≤ 2 * m := by
        have := Nat.zero_le ((p - k) * (2 * m + 1) / p)
        omega
      apply hn ⟨(x + 2 * i.val - q) / 2, by unfold q; omega⟩
      unfold offset
      dsimp
      unfold q
      split <;> omega
  · intro h
    funext j
    by_contra! hj
    obtain ⟨k, hk, hkp, heq⟩ := (he j).mp (Bool.eq_true_of_not_eq_false hj)
    specialize h k hk hkp
    change (k * q / p % 2 = 0 → _) ∧ (k * q / p % 2 = 1 → _) at h
    unfold offset q at heq
    unfold q at h
    split at heq <;> omega

/-- Any zero forces constant quotient parity. The half containing the zero
determines which divisibility condition holds. -/
theorem zero_dvd (hp : 0 < p) (hc : p.Coprime (2 * m + 1)) {i : Fin m}
    (hz : ZeroAt p i) : p ∣ m ∨ p ∣ m + 1 := by
  by_cases hp' : 1 < p
  · have h := (zero_iff hp hc i).mp hz
    have hf (k) (hk : 0 < k) (hkp : k < p) :
        k * (2 * m + 1) / p % 2 = if m ≤ 2 * i.val then 0 else 1 := by
      have h₁ := h k hk hkp
      have h₂ := h (p - k) (by omega) (by omega)
      have h₃ := complementary hc hk hkp
      dsimp only at h₁ h₂
      split <;> omega
    split at hf
    · exact .inl (parity_dvd hp' hc (by decide : 0 < 2) hf)
    · exact .inr (parity_dvd hp' hc (by decide : 1 < 2) hf)
  · simp [show p = 1 by omega]

/-- When p divides m, exactly the last d tap cuts read zero. -/
theorem zero_last (hp : 0 < p) (hc : p.Coprime (2 * m + 1)) (hd : m = p * d) (i : Fin m) :
    ZeroAt p i ↔ m ≤ i.val + d := by
  have he (k) (hk : k < p) : k * (2 * m + 1) / p = 2 * (k * d) := by
    have ha : k * (2 * m + 1) = 2 * (k * d) * p + k := by rw [hd]; ring
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.succ_mul (2 * (k * d))]
      omega
  rw [zero_iff hp hc]
  constructor
  · intro h
    by_cases h₁ : 1 < p
    · specialize h 1 (by decide) h₁
      dsimp only at h
      rw [he 1 h₁, one_mul] at h
      omega
    · rw [show p = 1 by omega, one_mul] at hd
      omega
  · intro h k hk hkp
    dsimp only
    rw [he k hkp]
    have : d ≤ k * d := by simpa using Nat.mul_le_mul_right d hk
    omega

/-- When p exceeds one and divides m+1, exactly the first d tap cuts read zero. -/
theorem zero_first (hp : 1 < p) (hc : p.Coprime (2 * m + 1)) (hd : m + 1 = p * d) (i : Fin m) :
    ZeroAt p i ↔ i.val < d := by
  have he (k) (hk : 0 < k) (hkp : k < p) : k * (2 * m + 1) / p + 1 = 2 * (k * d) := by
    have ha : k * (2 * m + 1) + k = 2 * (k * d) * p := by
      calc
        _ = 2 * k * (m + 1) := by ring
        _ = _ := by rw [hd]; ring
    have h₁ := Nat.div_mul_le_self (k * (2 * m + 1)) p
    have h₂ := Nat.lt_div_mul_add (a := k * (2 * m + 1)) (by omega : 0 < p)
    have hl := Nat.lt_of_mul_lt_mul_right (show
      k * (2 * m + 1) / p * p < 2 * (k * d) * p by omega)
    have hu := Nat.lt_of_mul_lt_mul_right (show 2 * (k * d) * p <
      (k * (2 * m + 1) / p + 2) * p by rw [add_mul, two_mul p]; omega)
    omega
  rw [zero_iff (by omega) hc]
  constructor
  · intro h
    specialize h (p - 1) (by omega) (by omega)
    have h₁ := he 1 (by decide) hp
    have h₂ := complementary hc (by decide : 0 < 1) hp
    rw [one_mul d] at h₁
    dsimp only at h
    omega
  · intro h k hk hkp
    have h₁ := he (p - k) (by omega) (by omega)
    have h₂ := complementary hc hk hkp
    have : d ≤ (p - k) * d := by simpa using Nat.mul_le_mul_right d (by omega : 1 ≤ p - k)
    have : d ≤ k * d := by simpa using Nat.mul_le_mul_right d hk
    dsimp only
    omega

end TDCSG.Tiling.TapDomino
