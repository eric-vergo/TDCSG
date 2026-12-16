/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tiling.ArcGrid

/-! # A square can require taps half a period apart -/

@[expose] public section

open TDCSG.Tensor.CrossingPower TDCSG.Tiling.ArcTest

namespace TDCSG.Tiling.ArcGrid

variable {n q d B : ℕ}

private abbrev square := PatternSynthesis.row (m := 2)

private theorem square_reads_iff_pairs (v : Word 2) (tap : Fin 2 → ℕ) :
    GridReads (masked square v) 2 q tap ↔ ∀ b c : Bool, ∃ k : Fin q,
      gridBit 2 q k.val (tap 0) = b ∧ gridBit 2 q k.val (tap 1) = c := by
  constructor
  · intro h b c
    have hrow : ∀ (v : Word 2) (b c : Bool), ∃ i : Fin (2 * 2),
        masked square v i 0 = b ∧ masked square v i 1 = c := by decide
    obtain ⟨i, h₀, h₁⟩ := hrow v b c
    obtain ⟨k, hk⟩ := h i
    exact ⟨k, (hk 0).trans h₀, (hk 1).trans h₁⟩
  · intro h i
    obtain ⟨k, h₀, h₁⟩ := h (masked square v i 0) (masked square v i 1)
    refine ⟨k, fun j ↦ ?_⟩
    fin_cases j
    · exact h₀
    · exact h₁

private theorem mod_eq_ite {x q : ℕ} (h : x < q + q) :
    x % q = if q ≤ x then x - q else x := by
  split
  · rename_i hq
    rw [Nat.mod_eq_sub_mod hq, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- For two taps at zero and `d`, the two true arcs must meet at one phase cell.
For an odd denominator at least five this is exactly a one-cell offset in
either direction. -/
theorem square_grid_iff (hn : 2 ≤ n) (v : Word 2) :
    GridReads (masked (PatternSynthesis.row (m := 2)) v) 2 (2 * n + 1)
      (fun j ↦ if j = 0 then 0 else d) ↔
      d * 2 % (2 * n + 1) = 1 ∨ d * 2 % (2 * n + 1) = 2 * n := by
  let q := 2 * n + 1
  have hq : 5 ≤ q := by dsimp [q]; omega
  let a := d * 2 % q
  have ha : a < q := Nat.mod_lt _ (by omega)
  change GridReads (masked square v) 2 q (fun j ↦ if j = 0 then 0 else d) ↔ a = 1 ∨ a = q - 1
  rw [square_reads_iff_pairs]
  change (∀ b c : Bool, ∃ k : Fin q,
    gridBit 2 q k.val 0 = b ∧ gridBit 2 q k.val d = c) ↔ a = 1 ∨ a = q - 1
  have first (k : Fin q) : gridBit 2 q k.val 0 = decide (q ≤ k.val + 2) := by
    simp only [gridBit, Nat.zero_mul, add_zero, Nat.mod_eq_of_lt k.isLt]
  have second (k : Fin q) : gridBit 2 q k.val d = decide (q ≤ (k.val + a) % q + 2) := by
    simp only [gridBit, a, Nat.add_mod_mod]
  constructor
  · intro h
    obtain ⟨k, h₀, h₁⟩ := h true true
    simp only [first, second, decide_eq_true_eq] at h₀ h₁
    have hka : k.val + a < q + q := by have := k.isLt; omega
    rw [mod_eq_ite hka] at h₁
    have hz : a = 0 ∨ a = 1 ∨ a = q - 1 := by
      have := k.isLt
      split at h₁ <;> omega
    rcases hz with hzero | hshift
    · obtain ⟨l, hlt, hlf⟩ := h true false
      rw [first] at hlt
      rw [second, hzero, add_zero, Nat.mod_eq_of_lt l.isLt, hlt] at hlf
      contradiction
    · exact hshift
  · intro hs b c
    have witness (k : ℕ) (hk : k < q) (h₀ : decide (q ≤ k + 2) = b)
        (h₁ : decide (q ≤ (k + a) % q + 2) = c) :
        ∃ l : Fin q, gridBit 2 q l.val 0 = b ∧ gridBit 2 q l.val d = c :=
      ⟨⟨k, hk⟩, (first _).trans h₀, (second _).trans h₁⟩
    rcases hs with h | h
    · cases b <;> cases c
      · refine witness 0 (by omega) ?_ ?_
        · simp; omega
        · rw [h]
          simp [Nat.mod_eq_of_lt (show 1 < q by omega)]
          omega
      · refine witness (q - 3) (by omega) ?_ ?_
        · simp; omega
        · rw [h, Nat.mod_eq_of_lt (by omega)]
          simp; omega
      · refine witness (q - 1) (by omega) ?_ ?_
        · simp; omega
        · rw [h, show q - 1 + 1 = q by omega, Nat.mod_self]
          simp; omega
      · refine witness (q - 2) (by omega) ?_ ?_
        · simp; omega
        · rw [h, Nat.mod_eq_of_lt (by omega)]
          simp; omega
    · cases b <;> cases c
      · refine witness 1 (by omega) ?_ ?_
        · simp; omega
        · rw [h, show 1 + (q - 1) = q by omega, Nat.mod_self]
          simp; omega
      · refine witness 0 (by omega) ?_ ?_
        · simp; omega
        · rw [h, Nat.mod_eq_of_lt (by omega)]
          simp; omega
      · refine witness (q - 2) (by omega) ?_ ?_
        · simp; omega
        · rw [h, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          simp; omega
      · refine witness (q - 1) (by omega) ?_ ?_
        · simp; omega
        · rw [h, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          simp; omega

private theorem reads_square_add (v : Word 2) (c d : ℕ) :
    ReadsAt (masked square v) (2 / ((2 * n + 1 : ℕ) : ℝ))
      (fun j ↦ if j = 0 then c else c + d) ↔
      ReadsAt (masked square v) (2 / ((2 * n + 1 : ℕ) : ℝ))
        (fun j ↦ if j = 0 then 0 else d) := by
  let a : ℝ := 2 / ((2 * n + 1 : ℕ) : ℝ)
  have ht (j : Fin 2) : (if j = 0 then c else c + d) = c + (if j = 0 then 0 else d) := by
    split <;> simp
  constructor
  · intro h i
    obtain ⟨x, hx⟩ := h i
    refine ⟨x + c * a, fun j ↦ ?_⟩
    simpa only [ht, PatternSynthesis.bit_shift] using hx j
  · intro h i
    obtain ⟨x, hx⟩ := h i
    refine ⟨x - c * a, fun j ↦ ?_⟩
    change CriticalRadius.Sturmian.bit a (x - c * a) (if j = 0 then c else c + d) = _
    rw [ht, PatternSynthesis.bit_shift, sub_add_cancel]
    exact hx j

/-- At slope `2/(2*n+1)` the two taps read all square rows if and only if
twice their separation has residue one or minus one. -/
theorem square_taps_iff (hn : 2 ≤ n) (v : Word 2) (tap : Fin 2 → ℕ) :
    ReadsAt (masked (PatternSynthesis.row (m := 2)) v) (2 / ((2 * n + 1 : ℕ) : ℝ)) tap ↔
      (max (tap 0) (tap 1) - min (tap 0) (tap 1)) * 2 % (2 * n + 1) = 1 ∨
        (max (tap 0) (tap 1) - min (tap 0) (tap 1)) * 2 % (2 * n + 1) = 2 * n := by
  have hpq : 2 < 2 * n + 1 := by omega
  have hcast : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  have ordered (t : Fin 2 → ℕ) (ht : t 0 ≤ t 1) :
      ReadsAt (masked square v) (2 / ((2 * n + 1 : ℕ) : ℝ)) t ↔
        (t 1 - t 0) * 2 % (2 * n + 1) = 1 ∨ (t 1 - t 0) * 2 % (2 * n + 1) = 2 * n := by
    have he : t = fun j ↦ if j = 0 then t 0 else t 0 + (t 1 - t 0) := by
      funext j
      fin_cases j
      · rfl
      · change t 1 = t 0 + (t 1 - t 0)
        omega
    conv_lhs => rw [he]
    rw [reads_square_add, hcast, readsAt_iff_gridReads hpq, square_grid_iff hn]
  rcases le_total (tap 0) (tap 1) with ht | ht
  · simpa only [max_eq_right ht, min_eq_left ht] using ordered tap ht
  · let t (j : Fin 2) := if j = 0 then tap 1 else tap 0
    have hswap : ReadsAt (masked square v) (2 / ((2 * n + 1 : ℕ) : ℝ)) tap ↔
        ReadsAt (masked square v) (2 / ((2 * n + 1 : ℕ) : ℝ)) t := by
      rw [hcast, readsAt_iff_gridReads hpq, readsAt_iff_gridReads hpq,
        square_reads_iff_pairs, square_reads_iff_pairs]
      change (∀ b c, ∃ k : Fin (2 * n + 1),
        gridBit 2 _ k.val (tap 0) = b ∧ gridBit 2 _ k.val (tap 1) = c) ↔
          ∀ b c, ∃ k : Fin (2 * n + 1),
            gridBit 2 _ k.val (tap 1) = b ∧ gridBit 2 _ k.val (tap 0) = c
      exact ⟨fun h b c ↦ let ⟨k, h₀, h₁⟩ := h c b; ⟨k, h₁, h₀⟩,
        fun h b c ↦ let ⟨k, h₀, h₁⟩ := h c b; ⟨k, h₁, h₀⟩⟩
    rw [hswap]
    have ht' : t 0 ≤ t 1 := ht
    rw [max_eq_left ht, min_eq_right ht]
    exact ordered t ht'

/-- Two taps can require an arbitrarily large span, even with independent
phases and every column mask. The least span at slope `2/(2*n+1)` is `n`. -/
theorem square_span_iff (hn : 2 ≤ n) (v : Word 2) :
    (∃ tap, SpanLE tap B ∧
      ReadsAt (masked (PatternSynthesis.row (m := 2)) v) (2 / ((2 * n + 1 : ℕ) : ℝ)) tap) ↔
      n ≤ B := by
  constructor
  · rintro ⟨tap, hB, hread⟩
    let d := max (tap 0) (tap 1) - min (tap 0) (tap 1)
    have hd : d ≤ B := by
      unfold d
      have h₀ := hB 0 1
      have h₁ := hB 1 0
      omega
    by_contra! h
    have hres := (square_taps_iff hn v tap).mp hread
    change d * 2 % (2 * n + 1) = 1 ∨ d * 2 % (2 * n + 1) = 2 * n at hres
    rw [Nat.mod_eq_of_lt (by omega)] at hres
    omega
  · intro hB
    let t (j : Fin 2) := if j = 0 then 0 else n
    refine ⟨t, fun j k ↦ ?_, (square_taps_iff hn v t).mpr ?_⟩
    · have hj : t j ≤ n := by dsimp [t]; split <;> simp
      omega
    · right
      change (max 0 n - min 0 n) * 2 % (2 * n + 1) = 2 * n
      rw [max_eq_right (Nat.zero_le n), min_eq_left (Nat.zero_le n), Nat.sub_zero,
        Nat.mod_eq_of_lt (by omega)]
      omega

end TDCSG.Tiling.ArcGrid
