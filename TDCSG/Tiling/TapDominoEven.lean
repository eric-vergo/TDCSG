/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.TapDominoParity

/-! # Full languages at the tight even denominator -/

@[expose] public section

namespace TDCSG.Tiling.TapDomino

variable {m p : ℕ}

/-- Each tap cut sees the same offsets, the even residues modulo the denominator. -/
private theorem even_offsets (i : Fin m) (f : ℕ → Prop) :
    (∃ j : Fin m, f (((2 * m - loc (i, 0)) * p + 2 * j.val * p) % (2 * m))) ↔
      ∃ x, x + 1 < 2 * m ∧ x % 2 = 0 ∧ f (x * p % (2 * m)) := by
  have h (j : Fin m) :
      ((2 * m - loc (i, 0)) * p + 2 * j.val * p) % (2 * m) =
        (if i.val ≤ j.val then 2 * j.val - 2 * i.val else 2 * m - 2 * i.val + 2 * j.val)
          * p % (2 * m) := by
    rw [← add_mul]
    split
    · rw [show 2 * m - loc (i, 0) + 2 * j.val = 2 * j.val - 2 * i.val + 2 * m by
        simp [loc]; omega, add_mul, Nat.add_mul_mod_self_left]
    · simp [loc]
  constructor
  · rintro ⟨j, hj⟩
    rw [h j] at hj
    split at hj <;> exact ⟨_, by omega, by omega, hj⟩
  · rintro ⟨x, hx, he, hf⟩
    let j : Fin m := ⟨if i.val + x / 2 < m then i.val + x / 2 else i.val + x / 2 - m,
      by split <;> omega⟩
    have hj : (if i.val ≤ j.val then 2 * j.val - 2 * i.val
        else 2 * m - 2 * i.val + 2 * j.val) = x := by
      dsimp [j]
      split_ifs <;> omega
    exact ⟨j, by rw [h, hj]; exact hf⟩

private theorem tap_hit (hp : 0 < p) (hc : p.Coprime (2 * m)) (i : Fin m) :
    (∃ j, cutWord p (2 * m) (i, 0) j = true) ↔ 1 < p := by
  simp only [cutWord, ArcGrid.gridBit, decide_eq_true_eq]
  rw [even_offsets (p := p) i (fun x ↦ 2 * m ≤ x + p)]
  constructor
  · rintro ⟨x, hx, -, h⟩
    obtain ⟨k, hk, hkp, -⟩ := (hit_iff hp hc hx).mp h
    omega
  · intro hp'
    have he := complementary hc (by decide : 0 < 1) hp'
    have ha := Nat.zero_le (1 * (2 * m) / p)
    have hb := Nat.zero_le ((p - 1) * (2 * m) / p)
    by_cases h : 1 * (2 * m) / p % 2 = 0
    · have hx : 1 * (2 * m) / p + 1 < 2 * m := by omega
      exact ⟨_, hx, h, (hit_iff hp hc hx).mpr ⟨1, by decide, hp', rfl⟩⟩
    · have hx : (p - 1) * (2 * m) / p + 1 < 2 * m := by omega
      exact ⟨_, hx, by omega, (hit_iff hp hc hx).mpr ⟨p - 1, by omega, by omega, rfl⟩⟩

private theorem even_short (hm : 0 < m) (hp : 0 < p) (hpq : p ≤ m) (hc : p.Coprime (2 * m)) :
    Full m p (2 * m) ↔ m = 1 ∨ 1 < p := by
  rw [full_iff hm (by omega) (.inl rfl)]
  constructor
  · intro hi
    by_contra! h
    have hz (i : Fin m) : cutWord p (2 * m) (i, 0) = fun _ ↦ false := by
      have he := mt (tap_hit hp hc i).mp (not_lt.mpr h.2)
      push Not at he
      exact funext fun j ↦ by simpa using he j
    have he := hi ((hz ⟨0, hm⟩).trans (hz ⟨1, by omega⟩).symm)
    simp at he
  · rintro (rfl | h)
    · rw [show p = 1 by omega]
      unfold Function.Injective
      decide
    · rintro ⟨i, b⟩ v he
      by_contra hne
      have hz := collision_zero hp (by omega) hc le_rfl hne he
      rcases show b = 0 ∨ b = 1 by omega with rfl | rfl
      · obtain ⟨j, hj⟩ := (tap_hit hp hc i).mpr h
        exact Bool.false_ne_true ((hz j).symm.trans hj)
      · exact Bool.false_ne_true ((hz i).symm.trans (successor_true hp (by omega) le_rfl i))

/-- Except at width one, only the two extreme reduced numerators fail at 2m. -/
theorem full_even_iff (hm : 0 < m) (hp : 0 < p) (hpq : p < 2 * m) (hc : p.Coprime (2 * m)) :
    Full m p (2 * m) ↔ m = 1 ∨ 1 < min p (2 * m - p) := by
  by_cases h : p ≤ m
  · rw [min_eq_left (by omega)]
    exact even_short hm hp h hc
  · rw [min_eq_right (by omega), full_complement hp hpq]
    exact even_short hm (by omega) (by omega) ((Nat.coprime_self_sub_left hpq.le).mpr hc)

end TDCSG.Tiling.TapDomino
