/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.PulsePrime
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-!
# Local signs inside one clock

Restriction to the additive subgroup of order `d` uses only rows and
columns of the observed table. At eight we also merge opposite rows
and keep one column of each opposite pair.
-/

@[expose] public section

open Matrix ZMod

namespace TDCSG.Physics.Pulse

noncomputable section

variable {N d : ℕ} [NeZero N] [NeZero d] {s : ZMod N → Prop}

/-- Label `i` in the equally spaced subgroup of size `d`. -/
def tick (N : ℕ) (i : ZMod d) : ZMod N := ↑(N / d * i.val)

/-- Take the same equally spaced rows and columns. -/
def restrict (s : ZMod N → Prop) (d n : ℕ) :=
  (table s n).submatrix (tick N : ZMod d → ZMod N) (tick N : ZMod d → ZMod N)

/-- Strides descend by ordinary reduction, including strides singular on the full clock. -/
theorem Single.restrict_entry (h : Single s) (hd : d ∣ N) (n : ℕ) (i j : ZMod d) :
    restrict s d n i j = if i = n * j then 1 else 0 := by
  have he := Nat.div_mul_cancel hd
  have hq : N / d ≠ 0 := by
    intro hq
    rw [hq, zero_mul] at he
    exact NeZero.ne N he.symm
  have hm : tick N i = n * tick N j ↔ i = n * j := by
    simp only [tick, ← Nat.cast_mul, natCast_eq_natCast_iff, mul_left_comm n (N / d)]
    have hx := Nat.ModEq.mul_left_cancel_iff' (a := i.val) (b := n * j.val) (m := d) hq
    rw [he, ← natCast_eq_natCast_iff _ _ d, Nat.cast_mul, natCast_zmod_val,
      natCast_zmod_val] at hx
    exact hx
  simp only [restrict, submatrix_apply, h.entry, hm]

/-- Odd prime signs from one larger clock. -/
theorem Single.prime_factor (h : Single s) {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (hd : p ∣ N) (n : ℕ) : (restrict s p n).det = legendreSym p n := by
  have h₀ : Single (fun i : ZMod p ↦ i = 0) := by
    exact ⟨0, ⟨rfl, by simp⟩, fun i hi ↦ hi.1⟩
  have he : restrict s p n = table (fun i : ZMod p ↦ i = 0) n := by
    ext i j
    rw [h.restrict_entry hd, h₀.entry]
  rw [he, h₀.quadratic hp, legendreSym, Int.cast_natCast]

private lemma small_sign {α : Type} [DecidableEq α] [Fintype α]
    (M : Matrix α α ℤ) (f : α → α) (a b c d : α) (hab : a ≠ b) (hcd : c ≠ d) (v : ℤ)
    (he : ∀ i j, M i j = if i = f j then 1 else 0)
    (hs : (f a = f b ∧ v = 0) ∨ ((∀ x, f x = x) ∧ v = 1) ∨
      ((∀ x, f x = Equiv.swap c d x) ∧ v = -1)) : M.det = v := by
  rcases hs with ⟨hf, rfl⟩ | ⟨hf, rfl⟩ | ⟨hf, rfl⟩
  · exact det_zero_of_column_eq hab fun i ↦ by rw [he, he, hf]
  · have h : M = 1 := by ext i j; rw [he, hf, Matrix.one_apply]
    rw [h, det_one]
  · have h : M = (1 : Matrix α α ℤ).submatrix id (Equiv.swap c d) := by
      ext i j
      rw [he, hf, submatrix_apply, Matrix.one_apply, id_eq]
    rw [h, det_permute', Equiv.Perm.sign_swap hcd, det_one]
    simp

/-- The four-point determinant is the odd sign of conductor four. -/
theorem Single.four (h : Single s) (hd : 4 ∣ N) (n : ℕ) : (restrict s 4 n).det = χ₄ n := by
  apply small_sign _ (fun i : ZMod 4 ↦ n * i) 0 2 1 3 (by decide) (by decide) _
    (h.restrict_entry hd n)
  generalize (n : ZMod 4) = u
  revert u
  decide

/-- The five classes of `x` and `-x` at order eight. -/
def fold (x : ZMod 8) : Fin 5 :=
  ⟨min x.val (8 - x.val), by omega⟩

/-- One input per class and the sum of the output masses in each class. -/
def folded (s : ZMod N → Prop) (n : ℕ) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j ↦ ∑ x : ZMod 8, if i = fold x then restrict s 8 n x j.val else 0

/-- Folding before taking the determinant gives the even primitive sign at eight. -/
theorem Single.eight (h : Single s) (hd : 8 ∣ N) (n : ℕ) : (folded s n).det = χ₈ n := by
  apply small_sign _ (fun j ↦ fold (n * (j.val : ZMod 8))) 0 4 1 3
    (by decide) (by decide)
  · intro i j
    rw [folded, of_apply, Finset.sum_eq_single (n * (j.val : ZMod 8))]
    · simp [h.restrict_entry hd]
    · intro x _ hx
      simp [h.restrict_entry hd, hx]
    · simp
  · generalize (n : ZMod 8) = u
    revert u
    decide

/-- The second primitive sign at eight is a product of two measured determinants. -/
theorem Single.eight' (h : Single s) (hd : 8 ∣ N) (n : ℕ) :
    (restrict s 4 n).det * (folded s n).det = χ₈' n := by
  rw [h.four (dvd_trans (by decide : 4 ∣ 8) hd), h.eight hd]
  simpa using (χ₈'_int_eq_χ₄_mul_χ₈ n).symm

end

end TDCSG.Physics.Pulse
