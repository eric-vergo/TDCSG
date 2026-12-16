/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.RimShiftBasic
import Mathlib.Data.Nat.ModEq

/-!
# Deletion collisions between rotations
-/

@[expose] public section

namespace TDCSG.Smoothing.Horseshoe.Rim.RimShift

open Deletion

variable {α : Type}

/-- Two distinct cyclic starts have identical substrings of length `z.length / 3`. -/
def Repeated (z : List α) : Prop :=
  ∃ a b : Fin z.length, a ≠ b ∧ ∀ k : Fin (z.length / 3),
    z[(k.val + a.val) % z.length]? = z[(k.val + b.val) % z.length]?

private theorem erase_rotate (z : List α) (t i : ℕ) (hi : i < (z.rotate t).length) :
    ∃ j < z.length, List.IsRotated (z.eraseIdx j) ((z.rotate t).eraseIdx i) := by
  let p := z.take (t % z.length)
  let q := z.drop (t % z.length)
  have hpq : p ++ q = z := List.take_append_drop _ _
  have hr : z.rotate t = q ++ p := List.rotate_eq_drop_append_take_mod
  rw [hr, ← hpq]
  rw [hr, List.length_append] at hi
  by_cases h : i < q.length
  · have hh : p.length ≤ p.length + i := by omega
    refine ⟨p.length + i, by simp only [List.length_append]; omega, p.length, ?_⟩
    rw [List.eraseIdx_append_of_length_le hh, Nat.add_sub_cancel_left,
      List.eraseIdx_append_of_lt_length h, List.rotate_append_length_eq]
  · have hh : i - q.length < p.length := by omega
    refine ⟨i - q.length, by simp only [List.length_append]; omega,
      (p.eraseIdx (i - q.length)).length, ?_⟩
    rw [List.eraseIdx_append_of_length_le (by omega : q.length ≤ i),
      List.eraseIdx_append_of_lt_length hh, List.rotate_append_length_eq]

/-- A common linear survivor of two rotations yields a common cyclic survivor. -/
theorem clash_of_collision_rotate {x y : List α} {t u : ℕ}
    (hc : Collision (x.rotate t) (y.rotate u)) : Clash x y := by
  obtain ⟨i, hi, j, hj, h⟩ := hc
  obtain ⟨p, hp, hpr⟩ := erase_rotate x t i hi
  obtain ⟨q, hq, hqr⟩ := erase_rotate y u j hj
  exact ⟨p, hp, q, hq, hpr.trans (h ▸ hqr.symm)⟩

private theorem survivor_interval {N i j : ℕ} (hi : i < N) (hj : j < N) :
    ∃ a, ∀ k < N / 3, a + k < N - 1 ∧
      (a + k < i ↔ a < i) ∧ (a + k < j ↔ a < j) := by
  let b := min i j
  let c := max i j
  have hb : b ≤ i ∧ b ≤ j := ⟨min_le_left _ _, min_le_right _ _⟩
  have hc : i ≤ c ∧ j ≤ c := ⟨le_max_left _ _, le_max_right _ _⟩
  have hh : (b = i ∧ c = j) ∨ (b = j ∧ c = i) := by
    rcases le_total i j with h | h
    · exact .inl ⟨min_eq_left h, max_eq_right h⟩
    · exact .inr ⟨min_eq_right h, max_eq_left h⟩
  by_cases h₁ : N / 3 ≤ b
  · exact ⟨0, fun k hk ↦ by omega⟩
  by_cases h₂ : b + N / 3 ≤ c
  · exact ⟨b, fun k hk ↦ by rcases hh with h | h <;> omega⟩
  · exact ⟨c, fun k hk ↦ by rcases hh with h | h <;> omega⟩

private theorem twice_mod_ne {N t u δ γ : ℕ} (ht : t < N / 2) (hu : u < N / 2)
    (hne : t ≠ u) (hδ : δ ≤ 1) (hγ : γ ≤ 1) :
    ¬ (2 * t + δ ≡ 2 * u + γ [MOD N]) := by
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 2 * t + δ < N),
    Nat.mod_eq_of_lt (by omega : 2 * u + γ < N)]
  omega

private theorem survivor_entry (z : List α) {i t a k : ℕ}
    (hk : a + k < z.length - 1) (h : a + k < i ↔ a < i) :
    ((z.rotate t).eraseIdx i)[a + k]? =
      z[(k + (a + (t + if a < i then 0 else 1)) % z.length) % z.length]? := by
  rw [List.getElem?_eraseIdx]
  by_cases hi : a < i
  · rw [ite_eq_left hi, ite_eq_left (h.mpr hi), List.getElem?_rotate (by omega)]
    simp only [Nat.add_mod_mod]
    congr 2
    omega
  · rw [ite_eq_right hi, ite_eq_right (fun hh ↦ hi (h.mp hh)), List.getElem?_rotate (by omega)]
    simp only [Nat.add_mod_mod]
    congr 2
    omega

/-- Every other cyclic start of a word with distinct short substrings gives a
linear one-deletion code. -/
theorem eq_of_collision_even_rotate {z : List α} (hz : ¬Repeated z)
    {t u : Fin (z.length / 2)}
    (hc : Collision (z.rotate (2 * t.val)) (z.rotate (2 * u.val))) : t = u := by
  by_contra hne
  obtain ⟨i, hi, j, hj, h⟩ := hc
  rw [List.length_rotate] at hi hj
  obtain ⟨a, ha⟩ := survivor_interval hi hj
  let δ : ℕ := if a < i then 0 else 1
  let γ : ℕ := if a < j then 0 else 1
  have hδ : δ ≤ 1 := by unfold δ; split <;> omega
  have hγ : γ ≤ 1 := by unfold γ; split <;> omega
  have hN : 0 < z.length := by omega
  refine hz ⟨⟨(a + (2 * t.val + δ)) % z.length, Nat.mod_lt _ hN⟩,
    ⟨(a + (2 * u.val + γ)) % z.length, Nat.mod_lt _ hN⟩, ?_, ?_⟩
  · intro he
    exact twice_mod_ne t.isLt u.isLt (fun e ↦ hne (Fin.ext e)) hδ hγ
      (Nat.ModEq.add_left_cancel' a (congrArg Fin.val he))
  · intro k
    obtain ⟨hk, hki, hkj⟩ := ha k.val k.isLt
    have he := congrArg (fun l : List α ↦ l[a + k.val]?) h
    rwa [survivor_entry z hk hki, survivor_entry z hk hkj] at he

end TDCSG.Smoothing.Horseshoe.Rim.RimShift
