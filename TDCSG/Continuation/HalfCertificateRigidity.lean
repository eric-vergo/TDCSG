/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6
-/
module

public import TDCSG.Continuation.HalfCertificateCarry

/-!
# From the first six equal traces to rigidity

At a first discrepancy the next difference is odd. One of the two indices
is even, so multiplication by the phase at two detects a phase mismatch.
A third consecutive discrepancy then contradicts multiplication by three.
-/

@[expose] public section

namespace TDCSG.Continuation.RealThermal.Half

variable {X Y : ℕ → ℕ} {u v : Bool} {k : ℕ}

private theorem small {i : ℕ} (hi : i ∈ options u 3) : i < 13 := by
  cases u <;> simp [options] at hi <;> omega

private theorem two (hx : Codes u X) (hy : Codes v Y)
    (he : ∀ i, 1 ≤ i → i ≤ 6 → read X i = read Y i) : X 2 = Y 2 := by
  have ht : ∀ (u v : Bool) (a b : Fin 13), a.val ∈ options u 2 → b.val ∈ options v 2 →
      digit a.val = digit b.val → digit (mul a.val a.val) = digit (mul b.val b.val) →
      a.val = b.val := by decide +kernel
  have ha := he 2 (by decide) (by decide)
  have hb := he (2 * 2) (by decide) (by decide)
  simp only [read, hx.prod, hy.prod, sub_left_inj, Int.natCast_inj] at ha hb
  exact ht _ _ ⟨_, small (hx.mem 2)⟩ ⟨_, small (hy.mem 2)⟩ hx.first hy.first ha hb

private theorem even_quartic (hx : Codes true X) (i : ℕ) : read X i % 2 = 0 := by
  have ht : ∀ a : Fin 13, a.val ∈ options true 3 → digit a.val % 2 = 0 := by decide
  have h := ht ⟨_, small (hx.mem i)⟩ (hx.mem i)
  dsimp only at h
  unfold read
  omega

private theorem sextic (hx : Codes u X) (hy : Codes v Y)
    (ht : X 2 = Y 2) (hodd : (read X (k + 1) - read Y (k + 1)) % 2 = 1)
    (he : ∀ i, 1 ≤ i → i < k → read X i = read Y i)
    (hk : 6 < k) (hne : read X k ≠ read Y k) :
    u = false ∧ v = false ∧ (X 2 = 2 ∨ X 2 = 4) := by
  have htwo : X 2 = 3 ∨ (X 2 = 0 ∨ X 2 = 6 ∨ X 2 = 12) ∨
      (u = false ∧ v = false ∧ (X 2 = 2 ∨ X 2 = 4)) := by
    have hx' := hx.first
    have hy' := hy.first
    cases u <;> cases v <;> simp [options] at * <;> omega
  rcases htwo with h | ha | h
  · have hu : u = true := by have ha := hx.first; cases u <;> simp [options, h] at *
    have hv : v = true := by have ha := hy.first; cases v <;> simp [options, ← ht, h] at *
    subst u v
    have ha := even_quartic hx (k + 1)
    have hb := even_quartic hy (k + 1)
    omega
  · have hb : ∀ (a x y : Fin 13), a.val = 0 ∨ a.val = 6 ∨ a.val = 12 →
        digit x.val = digit y.val → digit (mul a.val x.val) = digit (mul a.val y.val) := by
      decide +kernel
    have hc (i : ℕ) (hi : 1 ≤ i) (hi' : i < k) : read X (2 * i) = read Y (2 * i) := by
      have hh := he i hi hi'
      simp only [read, hx.prod, hy.prod, ← ht, sub_left_inj, Int.natCast_inj] at hh ⊢
      exact hb ⟨_, small (hx.mem 2)⟩ ⟨_, small (hx.mem i)⟩ ⟨_, small (hy.mem i)⟩ ha hh
    by_cases hd : k % 2 = 0
    · exact (hne (by rw [show k = 2 * (k / 2) by omega]; exact hc _ (by omega) (by omega))).elim
    have hh := hc ((k + 1) / 2) (by omega) (by omega)
    rw [show 2 * ((k + 1) / 2) = k + 1 by omega] at hh
    omega
  exact h

private theorem detect (hx : Codes false X) (hy : Codes false Y)
    (ht : X 2 = Y 2) (ha : X 2 = 2 ∨ X 2 = 4) (i : ℕ) (he : read X i = read Y i) :
    X i = Y i ∨ read X (2 * i) - read Y (2 * i) = 3 ∨
      read X (2 * i) - read Y (2 * i) = -3 := by
  have h : ∀ a : Fin 13, a.val = 2 ∨ a.val = 4 → ∀ x y : Fin 13,
      x.val ∈ options false 3 → y.val ∈ options false 3 → digit x.val = digit y.val →
      x.val = y.val ∨ digit (mul a.val x.val) = digit (mul a.val y.val) + 3 ∨
      digit (mul a.val y.val) = digit (mul a.val x.val) + 3 := by decide +kernel
  simp only [read, sub_left_inj, Int.natCast_inj] at he
  have hh := h ⟨_, small (hx.mem 2)⟩ ha ⟨_, small (hx.mem i)⟩ ⟨_, small (hy.mem i)⟩
    (hx.mem i) (hy.mem i) he
  simp only [read, hx.prod, hy.prod, ← ht]
  dsimp only at hh
  omega

private theorem third (hx : Codes false X) (hy : Codes false Y)
    (ht : X 2 = Y 2) (ha : X 2 = 2 ∨ X 2 = 4)
    (he : ∀ i, 1 ≤ i → i < k → read X i = read Y i)
    (hk : 6 < k) (hn : ∀ i, k ≤ i → i ≤ k + 2 → read X i ≠ read Y i) : False := by
  have eq (i : ℕ) (hi : 1 ≤ i) (hi' : 2 * i < k) : X i = Y i := by
    have hd := detect hx hy ht ha i (he i hi (by omega))
    rw [he (2 * i) (by omega) hi'] at hd
    omega
  let i := (k + 2) / 3
  have hi : k ≤ 3 * i ∧ 3 * i ≤ k + 2 := by unfold i; omega
  apply hn _ hi.1 hi.2
  rw [read, read, hx.prod, hy.prod, eq 3 (by decide) hk, eq i (by omega) (by omega)]

private theorem obstruction (hx : Codes u X) (hy : Codes v Y)
    (ht : X 2 = Y 2) (hk : 6 < k) (hne : read X k ≠ read Y k)
    (he : ∀ i, 1 ≤ i → i < k → read X i = read Y i)
    (hp : ∃ R, Prefix (read X) (read Y) false (k + 2) R) : False := by
  obtain ⟨R, hr⟩ := hp
  have hzero (i : ℕ) (hi : i < k) :
      forward (read X) (read Y) i = 0 ∧ R i = 0 := by
    induction i with
    | zero => exact ⟨rfl, hr.back⟩
    | succ i ih =>
      obtain ⟨hf, hb⟩ := ih (by omega)
      have hh := hr.step (i + 1) (by omega) (by omega)
      simp [he _ (by omega) hi, hb] at hh
      simp [forward, hf, he _ (by omega) hi, hh]
  obtain ⟨hf, hb⟩ := hzero (k - 1) (by omega)
  have ha := hr.step k (by omega) (by omega)
  have hb' := hr.step (k + 1) (by omega) (by omega)
  have hc := hr.step (k + 2) (by omega) (by omega)
  have hu := abs_lt.mp (hr.bound k (by omega))
  have hv := abs_lt.mp (hr.bound (k + 1) (by omega))
  have hf' : forward (read X) (read Y) k = read X k - read Y k := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), forward, hf]
    simp [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, hb] at ha hb' hc
  rw [show k + 2 - 1 = k + 1 by omega] at hc
  rw [forward, hf'] at hv
  have hodd : (read X (k + 1) - read Y (k + 1)) % 2 = 1 := by omega
  obtain ⟨rfl, rfl, htwo⟩ := sextic hx hy ht hodd he hk hne
  have hd (j : ℕ) (hj : k ≤ j) (hj' : j ≤ k + 1) (hj'' : j % 2 = 0) :
      read X j = read Y j ∨ read X j - read Y j = 3 ∨ read X j - read Y j = -3 := by
    have hh := detect hx hy ht htwo (j / 2) (he _ (by omega) (by omega))
    rw [show 2 * (j / 2) = j by omega] at hh
    rcases hh with he' | hh
    · left
      have hm := congrArg (mul (X 2)) he'
      rw [← hx.prod, ht, ← hy.prod, show 2 * (j / 2) = j by omega] at hm
      rw [read, read, hm]
    exact .inr hh
  have ho : k % 2 = 1 := by
    by_contra h
    have hh := hd k le_rfl (by omega) (by omega)
    omega
  have hh := hd (k + 1) (by omega) le_rfl (by omega)
  apply third hx hy ht htwo he hk
  intro i hi hi'
  have hi'' : i = k ∨ i = k + 1 ∨ i = k + 2 := by omega
  rcases hi'' with rfl | rfl | rfl <;> omega

/-- The first six traces and the two carry laws determine the entire trace row. -/
theorem rigid (hx : Codes u X) (hy : Codes v Y)
    (he : ∀ i, 1 ≤ i → i ≤ 6 → read X i = read Y i)
    (hp : ∀ n, ∃ R, Prefix (read X) (read Y) false n R) :
    ∀ i, 1 ≤ i → read X i = read Y i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases h : i ≤ 6
    · exact he i hi h
    exact Classical.byContradiction fun hn ↦ obstruction hx hy (two hx hy he) (by omega) hn
      (fun j hj hj' ↦ ih j hj' hj) (hp _)

end TDCSG.Continuation.RealThermal.Half
