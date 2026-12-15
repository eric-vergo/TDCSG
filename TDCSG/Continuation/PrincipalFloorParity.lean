/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.PrincipalFloorParityBound

/-!
# The first differing odd prime determines the order through 19/25
-/

@[expose] public section

noncomputable section

namespace TDCSG.Continuation.PrincipalFloor

open ExceptionalReading

variable {x : ℝ} {n m p : ℕ}

theorem First.order (h : First n m p) (hn : 0 < n) (hm : 0 < m)
    (hp : 2 ∣ n ↔ 2 ∣ m) (hx : x ∈ Set.Ioc (0 : ℝ) (19 / 25)) :
    principal m x < principal n x := by
  have h₂ : Nat.Coprime 2 n ↔ Nat.Coprime 2 m := by
    rw [Nat.prime_two.coprime_iff_not_dvd, Nat.prime_two.coprime_iff_not_dvd, hp]
  have hl : 2 < p := h.prime.two_le.lt_of_ne fun he ↦ by
    subst p
    exact h.right (h₂.mp h.left)
  refine unrestrict Nat.prime_two hn hm h₂ ?_ hx
  intro y hy
  have h' := h.restrict Nat.prime_two hl
  have hn' := Nat.mul_pos Nat.prime_two.pos hn
  have hm' := Nat.mul_pos Nat.prime_two.pos hm
  rcases (show 3 ≤ p from hl).eq_or_lt with he | hu
  · subst p
    have hd := Nat.prime_three.dvd_iff_not_coprime.mpr h.right
    exact restricted_order hn' hm' h' le_rfl (Nat.mul_dvd_mul (dvd_refl 2) hd) hy
  refine unrestrict Nat.prime_three hn' hm' (h'.earlier 3 (by decide) hu) ?_ hy
  intro z hz
  have hd : 6 ∣ 3 * (2 * m) := ⟨m, (mul_assoc 3 2 m).symm⟩
  exact restricted_order (Nat.mul_pos Nat.prime_three.pos hn')
    (Nat.mul_pos Nat.prime_three.pos hm') (h'.restrict Nat.prime_three hu) hu.le hd hz

/-- If the two positive levels have the same parity and their rows differ, no tie is
possible up to 19/25. -/
theorem same_parity (hn : 0 < n) (hm : 0 < m) (hi : Inequivalent
    (1 : DirichletCharacter ℂ n) (1 : DirichletCharacter ℂ m))
    (hp : 2 ∣ n ↔ 2 ∣ m) (hx : x ∈ Set.Ioc (0 : ℝ) (19 / 25)) :
    principal n x ≠ principal m x := by
  obtain ⟨p, h | h⟩ := first_index hn hm hi
  · exact (h.order hn hm hp hx).ne'
  · exact (h.order hm hn hp.symm hx).ne

end TDCSG.Continuation.PrincipalFloor
