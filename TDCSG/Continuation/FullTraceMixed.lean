/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.FullTraceCarry
public import TDCSG.Continuation.FullTraceIntegral

/-!
# The opposite-sign reduction at half weight

A trace congruence at index two supplies the missing odd orientation,
hence agreement of the projected readings at four. The carry then forces
the second digits into the twelfth roots or zero. Every later even index
has known factors, providing the next step for each odd index.
-/

@[expose] public section

open ComplexConjugate

namespace TDCSG.Continuation.RealThermal.Half.FullTrace

open DigitNorm OddTrace ThermalCover

variable {q b : ℕ} {x y : ℂ}

theorem Split.even (s : Split q b) : 2 ∣ q * b :=
  dvd_mul_of_dvd_left (dvd_trans (by decide : 2 ∣ 4) s.four) _

/-- Either a power-index observation or a trace congruence suffices to
finish the separation of a non-small digit. -/
theorem Same.resolve_iff (h : Same (q * b) x y) (s : Split q b)
    (hx : x ^ (q * b) = 1) (hn : ¬ Small x) (hy : y = 0 ∨ y ^ (q * b) = 1) :
    (Same (q * b) (x ^ q) (y ^ q) ∨ IsIntegral ℤ ((tr x - tr y) / 2)) ↔
      y = x ∨ conj y = x := by
  constructor
  · rintro (he | he)
    · exact h.of_power s hx hn hy he
    have ht := hy.resolve_left (fun hz ↦ h.not_small s hx hn (.inl hz))
    apply h.resolve s hx hn (s.digit ht)
    intro h₃
    exact odd_component s.pos s.odd hx (fun h ↦ h₃ (by rw [h, one_pow])) hy he
  rintro (rfl | rfl) <;> right <;> simp [tr, add_comm, isIntegral_zero]

private theorem small_same {m : ℕ} (hx : Small x) (hy : Small y) : Same m x y :=
  fun _ hf ↦ (hf.obs_zero hx).trans (hf.obs_zero hy).symm

private theorem same_square (s : Split q b) (hx : x = 0 ∨ x ^ (q * b) = 1)
    (hy : y = 0 ∨ y ^ (q * b) = 1) (h : Same (q * b) x y)
    (he : IsIntegral ℤ ((tr x - tr y) / 2)) : Same (q * b) (x ^ 2) (y ^ 2) := by
  by_cases hn : Small x
  · have hv : Small y := by
      by_contra ht
      exact h.symm.not_small s (hy.resolve_left (fun hz ↦ ht (.inl hz))) ht hn
    rw [sq, sq]
    exact small_same (hn.mul hn) (hv.mul hv)
  have hu := hx.resolve_left (fun hz ↦ hn (.inl hz))
  rcases (h.resolve_iff s hu hn hy).mp (.inr he) with rfl | rfl
  · exact fun _ _ ↦ rfl
  intro f _
  simp [obs, ← map_pow, add_comm]

variable {N M : ℕ} [NeZero N] [NeZero M] {χ : DirichletCharacter ℂ N}
  {ψ : DirichletCharacter ℂ M}

/-- Agreement at four follows from projection and the unprojected
congruence at two, without assuming projected equality at later indices. -/
theorem mixed_four (s : Split q b) (hχ : Allowed (q * b) χ) (hψ : Allowed (q * b) ψ)
    (h : (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re) (hs : χ (-1) ≠ ψ (-1)) :
    Same (q * b) (χ (4 : ℕ)) (ψ (4 : ℕ)) := by
  have he := mixed_second (Nat.mul_pos s.pos s.odd.pos) s.even hχ hψ h hs
  have ht := same_square s (hχ 2) (hψ 2) he (by simpa only [Nat.cast_ofNat] using integral_two hs h)
  rw [show 4 = 2 ^ 2 by decide, Nat.cast_pow, Nat.cast_pow, map_pow, map_pow]
  exact ht

/-- In a tie with opposite signs both rows would have to lie in the
twelfth-root alphabet with zero. -/
theorem mixed_small (s : Split q b) (hχ : Allowed (q * b) χ) (hψ : Allowed (q * b) ψ)
    (h : (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re) (hs : χ (-1) ≠ ψ (-1))
    (n : ℕ) : Small (χ n) ∧ Small (ψ n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simpa using And.intro (small_zero χ) (small_zero ψ)
    | 1 => exact ⟨.inr (by simp), .inr (by simp)⟩
    | 2 =>
      exact mixed_step s hχ hψ h hs (i := 1) (fun j hj ↦ ih j (by omega))
        (.inr (mixed_four s hχ hψ h hs))
    | i + 3 =>
      have prod (k : ℕ) (hk : k < i + 3) :
          Small (χ (2 * k : ℕ)) ∧ Small (ψ (2 * k : ℕ)) := by
        obtain ⟨ha, hb⟩ := ih 2 (by omega)
        obtain ⟨hc, hd⟩ := ih k hk
        rw [Nat.cast_mul, Nat.cast_mul, map_mul, map_mul]
        exact ⟨ha.mul hc, hb.mul hd⟩
      by_cases he : 2 ∣ i + 3
      · obtain ⟨k, hk⟩ := he
        exact hk.symm ▸ prod k (by omega)
      refine mixed_step s hχ hψ h hs (i := i + 2) (fun j hj ↦ ih j (by omega)) (.inl ?_)
      have hd : 2 ∣ i + 2 + 2 := by omega
      obtain ⟨k, hk⟩ := hd
      rw [hk]
      exact small_same (prod k (by omega)).1 (prod k (by omega)).2

end TDCSG.Continuation.RealThermal.Half.FullTrace
