/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.DoublingTensor
import Mathlib.Tactic.NormNum

/-!
# Entry bounds for closed star addition chains

Binary expansion supplies a chain for every positive exponent. The bound
in the opposite direction applies to this family of graphs only.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.DoublingTensor

open Fintype Tetrahedron

variable {n m : ℕ}

/-- Append a step adding either the current value (a doubling) or one. -/
def Chain.extend (c : Chain n m) (double : Bool) :
    Chain (n + 1) (if double then 2 * m + 1 else m + 1) where
  value := Fin.lastCases (m + 1) c.value
  jump := Fin.lastCases (if double then Fin.last (n + 1) else 0) (fun i => (c.jump i).castSucc)
  le i := by
    cases i using Fin.lastCases with
    | last => exact Fin.le_last _
    | cast j =>
      rw [Fin.lastCases_castSucc]
      exact Fin.castSucc_le_castSucc_iff.mpr (c.le j)
  start := by
    rw [← Fin.castSucc_zero (n := n + 1), Fin.lastCases_castSucc, c.start]
  step i := by
    rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
    cases i using Fin.lastCases with
    | last => rw [Fin.succ_last, Fin.lastCases_last, c.finish]
    | cast j => rw [← Fin.castSucc_succ, Fin.lastCases_castSucc, c.step]
  finish := by
    rw [Fin.lastCases_last, Fin.lastCases_last]
    cases double
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← Fin.castSucc_zero (n := n + 1), Fin.lastCases_castSucc, c.start]
    · simp only [↓reduceIte, Fin.lastCases_last]
      omega

private theorem binary (b m : ℕ) (hm : 0 < m) (hb : m + 1 < 2 ^ (b + 1)) :
    ∃ n, n + 1 ≤ 2 * b ∧ Nonempty (Chain n m) := by
  induction b generalizing m with
  | zero => norm_num at hb; omega
  | succ b ih =>
    rw [pow_succ _ (b + 1)] at hb
    by_cases h : m < 3
    · have hm' : m = 1 ∨ m = 2 := by omega
      rcases hm' with rfl | rfl
      · exact ⟨0, by omega, ⟨doubling 0⟩⟩
      · exact ⟨1, by omega, ⟨(doubling 0).extend false⟩⟩
    let p := (m - 1) / 2
    obtain ⟨n, hn, ⟨c⟩⟩ := ih p (by omega) (by omega)
    have hm' : m = 2 * p + 1 ∨ m = 2 * p + 1 + 1 := by omega
    rcases hm' with h₁ | h₂
    · rw [h₁]
      exact ⟨n + 1, by omega, ⟨c.extend true⟩⟩
    · rw [h₂]
      exact ⟨n + 2, by omega, ⟨(c.extend true).extend false⟩⟩

/-- The number of entries is at most twelve times the floor of the base-two
logarithm of `m + 1`, less two. The same graph works for every finite table. -/
theorem logarithmic (m : ℕ) (hm : 0 < m) :
    ∃ (n : ℕ) (c : Chain n m), card (Edge n) + 2 ≤ 12 * (m + 1).log2 ∧
      ∀ (A H : Type*) [AddGroup A] [Fintype A] [DecidableEq A] [Fintype H] [Nonempty H],
        contraction c (projection A H) = (card {d : A // m • d = 0} : ℚ) := by
  obtain ⟨n, hn, ⟨c⟩⟩ := binary (m + 1).log2 m hm Nat.lt_log2_self
  refine ⟨n, c, ?_, fun A H _ _ _ _ _ => contraction_eq A H c⟩
  rw [(sizes n).2]
  omega

/-- Each addition at most doubles the largest available value. -/
theorem Chain.bound (c : Chain n m) : m + 1 ≤ 2 ^ (n + 1) := by
  have aux (i : Fin (n + 1)) : c.value i ≤ 2 ^ i.val := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      cases i using Fin.cases with
      | zero => simp [c.start]
      | succ j =>
        have hj : j.castSucc < j.succ := by simp
        have h := (ih _ (lt_of_le_of_lt (c.le _) hj)).trans
          (Nat.pow_le_pow_right (by decide : 0 < 2) (c.le j.castSucc : _ ≤ _))
        rw [c.step, Fin.val_succ, pow_succ, mul_two]
        exact Nat.add_le_add (ih _ hj) h
  rw [← c.finish, pow_succ, mul_two]
  exact Nat.add_le_add (aux _) ((aux _).trans (Nat.pow_le_pow_right (by decide)
    (Fin.le_last _)))

/-- Pure doubling minimizes entry count among closed star chains for the same
Mersenne exponent. -/
theorem doubling_minimal (k : ℕ) (c : Chain n (2 ^ (k + 1) - 1)) :
    card (Edge k) ≤ card (Edge n) := by
  have h := c.bound
  rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))] at h
  rw [(sizes k).2, (sizes n).2]
  by_contra! hlt
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : n + 1 < k + 1)).not_ge h

/-- The four additions producing 2, 3, 6 and 12. -/
def eleven : Chain 3 11 := (((doubling 0).extend false).extend true).extend true

set_option maxRecDepth 4000 in
/-- Twenty-two entries distinguish the two abelian groups of order 121. -/
theorem eleven_separation (H : Type*) [Fintype H] [Nonempty H] :
    contraction eleven (projection (ZMod 121) H) = 11 ∧
    contraction eleven (projection (ZMod 11 × ZMod 11) H) = 121 := by
  have h₁ : card {d : ZMod 121 // 11 • d = 0} = 11 := by decide
  have h₂ : card {d : ZMod 11 × ZMod 11 // 11 • d = 0} = 121 := by decide
  rw [contraction_eq, contraction_eq, h₁, h₂]
  norm_num

end TDCSG.Physics.DoublingTensor
