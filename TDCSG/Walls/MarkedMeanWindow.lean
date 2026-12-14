/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MarkedMeanGeometry

/-!
# Reconstruction from translated membership probabilities

An interval gives one moving sum per starting phase. Summing these readings in steps
of the interval length gives an explicit inverse when the length is a unit. When it
is not a unit, a positive normalized law and a one-step shift can agree on every test.
-/

@[expose] public section

open Finset ZMod

namespace TDCSG.Walls.MarkedMean

noncomputable section

variable {N k : ℕ} [NeZero N]

/-- The mass of the next k sites starting at x. -/
def window (k : ℕ) (p : ZMod N → ℝ) (x : ZMod N) : ℝ :=
  ∑ i ∈ range k, p (x + (i : ZMod N))

open Classical in
/-- A moving sum is the probability of the physical flag after a prescribed number of turns. -/
theorem Placement.window_eq {R : ℝ} (P : Placement N R k) (hk : k ≤ N)
    (p : ZMod N → ℝ) (m : ℕ) :
    window k p (-(m : ZMod N)) =
      ∑ x, if flag R ((genA N R)^[m] (P.site x)) then p x else 0 := by
  simp only [P.turns, P.accepts]
  rw [window, ← sum_filter]
  refine sum_bij' (fun i _ ↦ -(m : ZMod N) + i) (fun x _ ↦ (x + m).val) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have h := mem_range.mp hi
    simp [val_natCast_of_lt (h.trans_le hk), h, add_right_comm]
  · exact fun _ hx ↦ mem_range.mpr (mem_filter.mp hx).2
  · intro i hi
    simpa [add_right_comm] using val_natCast_of_lt ((mem_range.mp hi).trans_le hk)
  · intro x _
    simp [add_comm x]
  · exact fun _ _ ↦ rfl

omit [NeZero N] in
/-- The successive differences compare sites one interval apart. -/
theorem window_step (p : ZMod N → ℝ) (x : ZMod N) :
    window k p x - window k p (x + 1) = p x - p (x + k) := by
  have h := (sum_range_succ (fun i ↦ p (x + (i : ZMod N))) k).symm.trans
    (sum_range_succ' _ _)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero,
    add_comm (_ : ZMod N) 1, ← add_assoc] at h
  unfold window
  rw [add_comm x 1]
  linarith

omit [NeZero N] in
private theorem window_add (p : ZMod N → ℝ) (x : ZMod N) (a b : ℕ) :
    window (a + b) p x = window a p x + window b p (x + a) := by
  simp only [window, sum_range_add, Nat.cast_add, add_assoc]

private theorem window_univ (p : ZMod N → ℝ) (x : ZMod N) :
    window N p x = ∑ j, p j := by
  rw [← Equiv.sum_comp (Equiv.addLeft x) p, window]
  exact sum_bij' (fun i _ ↦ (i : ZMod N)) (fun j _ ↦ j.val)
    (fun _ _ ↦ mem_univ _) (fun j _ ↦ mem_range.mpr j.val_lt)
    (fun _ h ↦ val_natCast_of_lt (mem_range.mp h))
    (fun _ _ ↦ natCast_zmod_val _) (fun _ _ ↦ rfl)

omit [NeZero N] in
private theorem window_mul (p : ZMod N → ℝ) (x : ZMod N) (r k : ℕ) :
    window (r * k) p x = ∑ i ∈ range r, window k p (x + ↑(i * k)) := by
  induction r with
  | zero => simp [window]
  | succ r ih => rw [Nat.succ_mul, window_add, ih, sum_range_succ]

/-- The inverse uses r readings at stride k and a known multiple of total mass. -/
theorem stride_sum (p : ZMod N → ℝ) (x : ZMod N) {r q : ℕ} (h : r * k = q * N + 1) :
    ∑ i ∈ range r, window k p (x + ↑(i * k)) = q * (∑ j, p j) + p x := by
  rw [← window_mul, h, window_add, window_mul]
  simp [window_univ, show ∀ y, window 1 p y = p y by simp [window]]

/-- The total and the moving sums suffice whenever the interval length is invertible. -/
theorem eq_of_window (hN : 1 < N) (h : k.Coprime N) {p q : ZMod N → ℝ}
    (ht : ∑ j, p j = ∑ j, q j) (hw : window k p = window k q) : p = q := by
  obtain ⟨u, hu⟩ := (isUnit_iff_coprime k N).mpr h
  let r := (↑(u⁻¹) : ZMod N).val
  have hr : r * k % N = 1 := by
    unfold r
    rw [← val_natCast, Nat.cast_mul, ← hu, natCast_zmod_val, Units.inv_mul,
      val_one_eq_one_mod, Nat.mod_eq_of_lt hN]
  have hdiv : r * k = r * k / N * N + 1 := by
    have he := Nat.mod_add_div' (r * k) N
    rw [hr, add_comm] at he
    exact he.symm
  funext x
  have he := stride_sum p x hdiv
  rw [ht, hw, stride_sum q x hdiv] at he
  exact add_left_cancel he.symm

/-- Strictly positive probability laws on the cycle. -/
def laws (N : ℕ) [NeZero N] : Set (ZMod N → ℝ) :=
  {p | (∀ j, 0 < p j) ∧ ∑ j, p j = 1}

/-- Even on positive probability laws coprimality is necessary and sufficient. -/
theorem window_injOn_iff (hN : 1 < N) :
    Set.InjOn (window k) (laws N) ↔ k.Coprime N := by
  refine ⟨fun H ↦ ?_, fun h _ hp _ hq ↦ eq_of_window hN h (hp.2.trans hq.2.symm)⟩
  by_contra hc
  let d := k.gcd N
  have hd : 1 < d := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
    ⟨(Nat.gcd_pos_of_pos_right k (by omega : 0 < N)).ne', hc⟩
  let f := castHom (Nat.gcd_dvd_right k N) (ZMod d)
  have hf : f k = 0 := by
    rw [map_natCast, natCast_eq_zero_iff]
    exact Nat.gcd_dvd_left k N
  let w (x : ZMod N) : ℝ := 1 + (f x).val
  let s := ∑ x, w x
  have hs : 0 < s := sum_pos (fun i _ ↦ by unfold w; positivity) univ_nonempty
  let p (x : ZMod N) := w x / s
  have hp : p ∈ laws N := by
    refine ⟨fun x ↦ by unfold p w; positivity, ?_⟩
    unfold p
    rw [← sum_div]
    exact div_self hs.ne'
  let q (x : ZMod N) := p (x + 1)
  have hq : q ∈ laws N :=
    ⟨fun x ↦ hp.1 _, (Equiv.sum_comp (Equiv.addRight 1) p).trans hp.2⟩
  have hw : window k p = window k q := by
    funext x
    have hper : p (x + k) = p x := by simp [p, w, map_add, hf]
    rw [show window k q x = window k p (x + 1) by simp [window, q, add_right_comm x _ 1],
      ← sub_eq_zero, window_step, hper, sub_self]
  have he := congrFun (H hp hq hw) 0
  have h₀ := (div_left_inj₀ hs.ne').mp (show w 0 / s = w (0 + 1) / s from he)
  simp [w, val_one_eq_one_mod, Nat.mod_eq_of_lt hd] at h₀

/-- At prime order all nonempty proper intervals work. -/
theorem prime_window (hN : N.Prime) (hk : 0 < k) (hlt : k < N) :
    Set.InjOn (window k) (laws N) := by
  rw [window_injOn_iff hN.one_lt, Nat.coprime_comm, hN.coprime_iff_not_dvd]
  exact Nat.not_dvd_of_pos_of_lt hk hlt

omit [NeZero N] in
private lemma coprime_near_half (hk : k % 2 = 1)
    (h : N = 2 * k + 2 ∨ N = 2 * k + 4) : k.Coprime N := by
  let d := k.gcd N
  have hd : d ∣ k := Nat.gcd_dvd_left k N
  have hd' : d ∣ N := Nat.gcd_dvd_right k N
  have hd₄ : d ∣ 4 := by
    have he := Nat.dvd_sub hd' (dvd_mul_of_dvd_right hd 2)
    rcases h with h | h
    · rw [show N - 2 * k = 2 by omega] at he
      exact he.trans (by decide)
    · rwa [show N - 2 * k = 4 by omega] at he
  have hcases : d = 1 ∨ d = 2 ∨ d = 4 := by
    have := Nat.le_of_dvd (by decide : 0 < 4) hd₄
    interval_cases d <;> norm_num at *
  change d = 1
  rcases hcases with h | h | h
  · exact h
  · rw [h] at hd; omega
  · rw [h] at hd; omega

/-- Except at order six, radius two admits a calibrated flag recovering the whole law. -/
theorem exists_coprime_two (hN : 3 ≤ N) (h₆ : N ≠ 6) :
    ∃ k, k.Coprime N ∧ 0 < k ∧ 2 * k ≤ N ∧ Nonempty (Placement N 2 k) := by
  by_cases ho : N % 2 = 1
  · refine ⟨N / 2, ?_, by omega, by omega, two_placement (by omega) (by omega) (by omega)⟩
    have hd := Nat.dvd_sub (Nat.gcd_dvd_right (N / 2) N)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left (N / 2) N) 2)
    rw [show N - 2 * (N / 2) = 1 by omega] at hd
    exact Nat.eq_one_of_dvd_one hd
  by_cases h : N % 4 = 0
  · exact ⟨N / 2 - 1, coprime_near_half (by omega) (by omega), by omega, by omega,
      two_placement (by omega) (by omega) (by omega)⟩
  exact ⟨N / 2 - 2, coprime_near_half (by omega) (by omega), by omega, by omega,
    two_placement (by omega) (by omega) (by omega)⟩

end

end TDCSG.Walls.MarkedMean
