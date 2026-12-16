/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.TapDominoCanonical
public import TDCSG.Tiling.ArcGrid

/-! # Twice-through walks at the first odd denominator -/

@[expose] public section

open TDCSG.Tensor.CrossingPower TDCSG.Tiling.ArcTest TDCSG.Tiling.ArcGrid
open TDCSG.Tiling.PatternSynthesis

namespace TDCSG.Tiling.TapDomino

variable {m p B : ℕ} {T : Fin (2 * m) → Word m}

/-- With one surplus cell, the column totals are obtained by duplicating one row. -/
theorem mass_iff :
    AtMass T p (2 * m + 1) ↔ ∃ k, ∀ j,
      (∑ i, if T i j then 1 else 0) + (if T k j then 1 else 0) = p := by
  let w (k i : Fin (2 * m)) := 1 + (if i = k then 1 else 0 : ℕ)
  have hw (k) : ∑ i, w k i = 2 * m + 1 := by simp [w, Finset.sum_add_distrib]
  have ht (k j) : (∑ i, if T i j then w k i else 0) =
      (∑ i, if T i j then 1 else 0) + (if T k j then 1 else 0) := by
    have he (i) : (if T i j then w k i else 0) =
        (if T i j then 1 else 0) + (if i = k then (if T k j then 1 else 0) else 0) := by
      by_cases hi : i = k <;> cases h : T k j <;> simp [hi, w, h]
    simp_rw [he, Finset.sum_add_distrib]
    simp
  constructor
  · rintro ⟨s, hs, hsum, hcols⟩
    obtain ⟨k, hk⟩ : ∃ k, 1 < s k := by
      by_contra! h
      have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h i
      simp [hsum] at hl
    have he : w k = s := by
      have hle (i) : w k i ≤ s i := by
        by_cases hi : i = k
        · subst i
          simp [w]
          omega
        · simp [w, hi]; have := hs i; omega
      exact funext fun i ↦ (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).mp
        ((hw k).trans hsum.symm) i (Finset.mem_univ i)
    exact ⟨k, fun j ↦ by rw [← ht, he, hcols]⟩
  · rintro ⟨k, hk⟩
    exact ⟨w k, fun i ↦ by simp [w], hw k, fun j ↦ (ht k j).trans (hk j)⟩

/-- At numerator equal to the width, phase cell m+i modulo 2m+1 reads row i. -/
theorem twice_grid : GridReads (row (m := m)) m (2 * m + 1) (fun j ↦ 2 * j.val) := by
  intro i
  refine ⟨⟨(m + i.val) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩, fun j ↦ ?_⟩
  have h : m + i.val + 2 * j.val * m = m + i.val - j.val + j.val * (2 * m + 1) := by
    rw [mul_add, mul_one, ← add_assoc, add_right_comm (m + i.val - j.val),
      Nat.sub_add_cancel (by omega)]
    ring
  simp only [gridBit, Nat.mod_add_mod, h, Nat.add_mul_mod_self_right, row, decide_eq_decide]
  by_cases hlt : m + i.val - j.val < 2 * m + 1
  · rw [Nat.mod_eq_of_lt hlt]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem twice_count (v : Word m) (j : Fin m) :
    (∑ i, if masked row v i j then (1 : ℕ) else 0) = m := by
  have h : Finset.univ.filter (fun i : Fin (2 * m) ↦ row i j = true) =
      Finset.Ioc ⟨j.val, by omega⟩ ⟨j.val + m, by omega⟩ := by
    ext i
    simp [Fin.lt_def, Fin.le_def]
  have hc : (Finset.univ.filter (fun i : Fin (2 * m) ↦ row i j = true)).card = m := by
    rw [h, Fin.card_Ioc]
    simp
  rw [Finset.sum_boole, Nat.cast_id]
  cases he : v j
  · simpa [masked, he] using hc
  · have heq := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : Fin (2 * m) ↦ row i j = true)
    rw [hc, Finset.card_univ, Fintype.card_fin] at heq
    have hd := Nat.add_left_cancel (heq.trans (two_mul m))
    simpa [masked, he, -row_true] using hd

private theorem opposite (i : Fin (2 * m)) :
    ∃ k, ∀ j, row k j = !(row i j) := by
  refine ⟨⟨if i.val < m then i.val + m else i.val - m, by split <;> omega⟩, fun j ↦ ?_⟩
  rw [Bool.eq_iff_iff]
  simp [row]
  split_ifs <;> omega

private theorem twice_mass_iff (hm : 0 < m) (v : Word m) :
    AtMass (masked row v) p (2 * m + 1) ↔ (p = m ∨ p = m + 1) ∧ ∃ i, row i = v := by
  rw [mass_iff]
  simp_rw [twice_count]
  constructor
  · rintro ⟨k, hk⟩
    have hp : p = m ∨ p = m + 1 := by
      have := hk ⟨0, hm⟩
      split at this <;> omega
    refine ⟨hp, ?_⟩
    rcases hp with rfl | rfl
    · refine ⟨k, funext fun j ↦ ?_⟩
      specialize hk j
      cases h₁ : v j <;> cases h₂ : row k j <;> simp [masked, h₁, h₂] at hk ⊢
    · obtain ⟨i, hi⟩ := opposite k
      refine ⟨i, funext fun j ↦ ?_⟩
      specialize hk j
      rw [hi]
      cases h₁ : v j <;> cases h₂ : row k j <;> simp [masked, h₁, h₂] at hk ⊢
  · rintro ⟨hp, i, rfl⟩
    rcases hp with rfl | rfl
    · exact ⟨i, fun j ↦ by simp [masked]⟩
    · obtain ⟨k, hk⟩ := opposite i
      exact ⟨k, fun j ↦ by simp [masked, hk]⟩

/-- The twice-through table requires a central numerator and the mask itself must
be a row. Under these conditions the universal span bound is attained. -/
theorem twice_iff (hm : 0 < m) (hp : 0 < p) (hpq : p < 2 * m + 1)
    (hc : p.Coprime (2 * m + 1)) (v : Word m) :
    (∃ tap, SpanLE tap B ∧ ReadsAt (masked row v) ((p : ℝ) / ↑(2 * m + 1 : ℕ)) tap) ↔
      2 * m - 2 ≤ B ∧ (p = m ∨ p = m + 1) ∧ ∃ i, row i = v := by
  have h : ReadsAt (masked row (fun _ : Fin m ↦ false))
      ((m : ℝ) / ↑(2 * m + 1 : ℕ)) (fun j ↦ 2 * j.val) := by
    rw [readsAt_iff_gridReads (by omega)]
    rw [show masked row (fun _ : Fin m ↦ false) = row by ext; simp [masked]]
    exact twice_grid
  obtain ⟨σ, e, he, -⟩ := sorted_order h (row_injective m)
  rw [TapDomino.span_iff hm (row_injective m) hpq (.inr rfl), unordered_iff hm hp hpq hc
    (row_injective m), twice_mass_iff hm]
  exact and_congr_right' (and_iff_left ⟨σ, e, he⟩)

end TDCSG.Tiling.TapDomino
