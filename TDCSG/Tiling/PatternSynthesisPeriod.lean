/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.PatternSynthesisStride

/-! # Least period of a mechanical control -/

@[expose] public noncomputable section

open Set TDCSG.CriticalRadius.Sturmian

namespace TDCSG.Tiling.PatternSynthesis

variable {m k p : ℕ} {s : Fin (2 * m) → ℕ} {w : ℕ → Bool} {a x : ℝ}

private def digit (w : ℕ → Bool) (n : ℕ) : ℤ := if w n then 1 else 0

private theorem balanced (hm : 0 < m) (h : Reads m k s w) (hw : Function.Periodic w (2 * m)) :
    ∑ n ∈ Finset.range (2 * m), digit w n = (m : ℤ) := by
  let j : Fin m := ⟨m - 1, by omega⟩
  let f : Fin (2 * m) → Fin (2 * m) := fun i ↦
    ⟨(s i + j.val * k) % (2 * m), Nat.mod_lt _ (by omega)⟩
  have hf : Function.Injective f := by
    intro i l he
    have e : (s i + j.val * k) % (2 * m) = (s l + j.val * k) % (2 * m) := congrArg Fin.val he
    have e' : Nat.ModEq (2 * m) (s i) (s l) := Nat.ModEq.add_right_cancel' (j.val * k) e
    apply row_injective m
    funext t
    rw [← h i, ← h l, ← hw.map_mod_nat (s i + _), ← hw.map_mod_nat (s l + _),
      e'.add_right (t.val * k)]
  have he : ∑ n ∈ Finset.range (2 * m), digit w n =
      ∑ n ∈ Finset.range (2 * m), if m ≤ n then (1 : ℤ) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    symm
    refine Fintype.sum_equiv (Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩)
      _ _ fun i ↦ ?_
    change (if m ≤ i.val then (1 : ℤ) else 0) =
      if w ((s i + j.val * k) % (2 * m)) then 1 else 0
    simp only [hw.map_mod_nat, h i j, row_true]
    dsimp [j]
    split <;> split <;> omega
  rw [he, Finset.sum_boole, show {n ∈ Finset.range (2 * m) | m ≤ n} =
    Finset.Ico m (2 * m) by ext; simp [and_comm], Nat.card_Ico, show 2 * m - m = m by omega]

private theorem step (ha : a ∈ Icc (0 : ℝ) 1) (x : ℝ) (n : ℕ) :
    digit (bit a x) n = ⌊x + ↑(n + 1 : ℕ) * a⌋ - ⌊x + n * a⌋ := by
  have hl := Int.floor_mono (show x + n * a ≤ x + ↑(n + 1 : ℕ) * a by
    push_cast; linarith [ha.1])
  have hu := Int.floor_mono (show x + ↑(n + 1 : ℕ) * a ≤ x + n * a + 1 by
    push_cast; linarith [ha.2])
  rw [Int.floor_add_one] at hu
  simp only [digit, bit, decide_eq_true_eq]
  split <;> omega

private theorem alternating (hm : 0 < m) (ha : a ∈ Icc (0 : ℝ) 1)
    (h : Reads m k s (bit a x)) (hw : Function.Periodic (bit a x) (2 * m)) :
    Function.Periodic (bit a x) 2 := by
  let d := digit (bit a x)
  have hd : Function.Periodic d (2 * m) := fun i ↦ by simp [d, digit, hw i]
  have hs : ∑ i ∈ Finset.range (2 * m), d i = (m : ℤ) := balanced hm h hw
  have hs' : ∑ i ∈ Finset.range (2 * m), d (i + 1) = (m : ℤ) := by
    have e := Finset.sum_range_succ' d (2 * m)
    rw [Finset.sum_range_succ, hs] at e
    have h0 : d (2 * m) = d 0 := by simpa using hd 0
    omega
  let f := fun i ↦ d i + d (i + 1)
  have he : ∑ i ∈ Finset.range (2 * m), f i = ∑ _i ∈ Finset.range (2 * m), (1 : ℤ) := by
    simp [f, Finset.sum_add_distrib, hs, hs']
    ring
  have hf (i : ℕ) : f i = ⌊x + ↑(i + 1 + 1 : ℕ) * a⌋ - ⌊x + i * a⌋ := by
    simp only [f, d, step ha]
    ring
  have hall : ∀ i ∈ Finset.range (2 * m), f i = 1 := by
    rcases le_total (2 * a) 1 with hl | hl
    · refine (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ ?_)).mp he
      rw [hf, sub_le_iff_le_add', ← Int.floor_add_one]
      exact Int.floor_mono (by push_cast; linarith)
    · symm at he
      have h' := (Finset.sum_eq_sum_iff_of_le (s := Finset.range (2 * m)) (f := fun _ ↦ (1 : ℤ))
        (g := f) (by
          intro i _
          rw [hf, le_sub_iff_add_le', ← Int.floor_add_one]
          exact Int.floor_mono (by push_cast; linarith))).mp he
      exact fun i hi ↦ (h' i hi).symm
  have hp : Function.Periodic f (2 * m) := fun i ↦ by
    simp only [f, hd i, Nat.add_right_comm i (2 * m) 1, hd (i + 1)]
  have hh (i : ℕ) : d i + d (i + 1) = 1 :=
    (hp.map_mod_nat i).symm.trans (hall _ (Finset.mem_range.mpr (Nat.mod_lt _ (by omega))))
  intro n
  have hn : d (n + 2) = d n := by linarith [hh n, hh (n + 1)]
  simp only [d, digit] at hn
  split at hn <;> split at hn <;> simp_all

/-- For two or more taps the counting bound cannot be attained by a mechanical
word. Equality would balance one full period and force alternation. -/
theorem Reads.mechanical_period (hm : 2 ≤ m) (ha : a ∈ Icc (0 : ℝ) 1)
    (h : Reads m k s (bit a x)) (hw : Function.Periodic (bit a x) p) (hp : 0 < p) :
    2 * m + 1 ≤ p := by
  have hle := h.period_le_bound hw hp
  by_contra! hlt
  obtain rfl : p = 2 * m := by omega
  have := h.period_le_bound (alternating (by omega) ha h hw) (by decide)
  omega

end TDCSG.Tiling.PatternSynthesis
