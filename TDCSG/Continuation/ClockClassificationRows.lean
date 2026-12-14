/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ClockClassificationSize

/-!
# Complete multiplication and the five sign rows

The first block is determined by the units. At six bins the resulting
single cut suppresses multiples of three and fails the sine test.
-/

@[expose] public section

open TDCSG.Physics.ReturnClock

namespace TDCSG.Continuation.ReciprocalGrid

noncomputable section

/-- Unit indicator with a sign reversal in the upper half. -/
def row (q n : ℕ) : ℝ :=
  if n.Coprime (2 * q) then if n % (2 * q) < q then 1 else -1 else 0

/-- The five integral clocks in terms of the cut coefficients. -/
def cuts (q : ℕ) : ℕ → ℤ :=
  if q = 10 then modTwenty else if q = 12 then modTwentyFour else singleCoefficient q

variable {q : ℕ} {c : ℕ → ℝ}

theorem cuts_add (hq : 0 < q) (n : ℕ) : cuts q (n + q) = -cuts q n := by
  unfold cuts
  split_ifs with h₁ h₂
  · subst q; exact alternating_add (by decide) _ _
  · subst q; exact alternating_add (by decide) _ _
  · exact alternating_add hq _ _

theorem cuts_nonneg {n : ℕ} (hn : n < q) : 0 ≤ cuts q n := by
  unfold cuts
  split_ifs with h₁ h₂
  · subst q; rw [modTwenty, alternating_of_lt hn]; split <;> decide
  · subst q; rw [modTwentyFour, alternating_of_lt hn]; split <;> decide
  · rw [singleCoefficient, alternating_of_lt hn]; split <;> decide

theorem cuts_mul (hs : PrimitiveSize q ∨ q = 6) (i j : ℕ) :
    cuts q (i * j) = cuts q i * cuts q j := by
  unfold cuts
  split_ifs with h₁ h₂
  · exact modTwenty_mul i j
  · exact modTwentyFour_mul i j
  · unfold PrimitiveSize at hs
    exact (singleCoefficient_mul_iff (by omega : 2 ≤ q)).mpr (by omega) i j

/-- All five cut mixtures give exactly the corresponding unit sign row. -/
theorem row_eq_cuts (hs : PrimitiveSize q ∨ q = 6) (n : ℕ) :
    row q n = (cuts q n : ℝ) := by
  have hq : 2 ≤ q := by unfold PrimitiveSize at hs; omega
  have h₁ : cuts q 1 = 1 := by
    rcases hs with (rfl | rfl | rfl | rfl) | rfl <;> decide
  symm
  refine (positive_table hq (c := fun i ↦ (cuts q i : ℝ)) (by simp [h₁])
    (fun i ↦ by simp [cuts_add (show 0 < q by omega)])
    (fun i hi ↦ by exact_mod_cast cuts_nonneg hi)
    (fun i j ↦ by simp [cuts_mul hs])).2 n

theorem row_add (hs : PrimitiveSize q ∨ q = 6) (n : ℕ) : row q (n + q) = -row q n := by
  have hq : 0 < q := by unfold PrimitiveSize at hs; omega
  simp only [row_eq_cuts hs, cuts_add hq, Int.cast_neg]

theorem row_nonneg {n : ℕ} (hn : n < q) : 0 ≤ row q n := by
  unfold row
  rw [Nat.mod_eq_of_lt (show n < 2 * q by omega), ite_eq_left hn]
  split <;> norm_num

theorem row_even (q n : ℕ) : row q (2 * n) = 0 := by
  have hn : ¬(2 * n).Coprime (2 * q) := by
    intro h
    exact (by decide : ¬Nat.Coprime 2 2)
      ((h.of_dvd_left (dvd_mul_right _ _)).of_dvd_right (dvd_mul_right _ _))
  exact ite_eq_right hn

theorem row_mul (hs : PrimitiveSize q ∨ q = 6) (i j : ℕ) :
    row q (i * j) = row q i * row q j := by
  simp only [row_eq_cuts hs, cuts_mul hs, Int.cast_mul]

/-- No complete clock exists outside the five explicit sign rows. -/
theorem complete_iff (hq : 2 ≤ q) (h₁ : c 1 = 1) (ha : ∀ n, c (n + q) = -c n)
    (hn : ∀ n < q, 0 ≤ c n) :
    (∀ i j, c (i * j) = c i * c j) ↔ (PrimitiveSize q ∨ q = 6) ∧ c = row q := by
  constructor
  · intro hm
    have ⟨he, hr⟩ := positive_table hq h₁ ha hn hm
    exact ⟨lowerUnit_size hq he (fun _ _ ↦ lowerUnit_mul hq h₁ ha hn hm), funext hr⟩
  · rintro ⟨hs, rfl⟩
    exact row_mul hs

/-- The unit character cannot descend to any proper divisor modulus. -/
theorem PrimitiveSize.witness (hs : PrimitiveSize q) {d : ℕ}
    (hd : d ∣ 2 * q) (hlt : d < 2 * q) :
    ∃ k : ℕ, k.Coprime (2 * q) ∧ k ≡ 1 [MOD d] ∧ row q k = -1 := by
  have hw : ∃ k : ℕ, k.Coprime (2 * q) ∧ k ≡ 1 [MOD d] ∧ cuts q k = -1 := by
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨3, by decide, by interval_cases d <;> first | decide | contradiction, by decide⟩
    · exact ⟨5, by decide, by interval_cases d <;> first | decide | contradiction, by decide⟩
    · exact modTwenty_primitive hd hlt
    · exact modTwentyFour_primitive hd hlt
  obtain ⟨k, hk, hk', hc⟩ := hw
  exact ⟨k, hk, hk', by simp [row_eq_cuts (Or.inl hs), hc]⟩

end

end TDCSG.Continuation.ReciprocalGrid
