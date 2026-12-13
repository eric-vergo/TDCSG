/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.CodeBasic
public import TDCSG.Physics.CodePatch
import Mathlib.Tactic.LinearCombination

/-!
# Cyclic quantum memory from binary necklaces

The encoder is a single function on complete words. For every known erased
site the remaining bits determine the lost bit by weight. Equal weights give
matching one-site statistics across the logical symbols. We specialize
the resulting isometry and recovery identities to the six-bit records.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace TDCSG.Physics.Code

variable {n : ℕ} {w : Bool → Fin n → Bool}

/-- Retained bits after one known erasure. -/
abbrev Rest (j : Fin n) := {k : Fin n // k ≠ j} → Bool

/-- Separate an erased bit and the remaining bits by a basis permutation. -/
def splitAt (j : Fin n) : (Fin n → Bool) ≃ Bool × Rest j where
  toFun v := (v j, fun k => v k.val)
  invFun p k := if h : k = j then p.1 else p.2 ⟨k, h⟩
  left_inv v := by
    funext k
    by_cases h : k = j <;> simp [h]
  right_inv p := by
    apply Prod.ext
    · simp
    · funext k
      simp [k.property]

/-- Uniform cyclic encoding before choosing an erasure site. -/
def cyclic (w : Bool → Fin n → Bool) (x : Bool → ℂ) (v : Fin n → Bool) : ℂ :=
  ∑ p : Bool × Fin n, if shift (w p.1) p.2 = v then x p.1 * uniform (Fin n) else 0

/-- The same list of words viewed in split coordinates at site `j`. -/
def site (w : Bool → Fin n → Bool) (j : Fin n) : Patch Bool (Fin n) Bool (Rest j) where
  lost p := shift (w p.1) p.2 j
  kept p k := shift (w p.1) p.2 k.val

theorem encode_eq_cyclic (w : Bool → Fin n → Bool) (j : Fin n) (x : Bool → ℂ)
    (e : Bool) (r : Rest j) :
    (site w j).encode x e r = cyclic w x ((splitAt j).symm (e, r)) := by
  apply Finset.sum_congr rfl
  intro p _
  refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
  rw [← (splitAt j).apply_eq_iff_eq (x := shift (w p.1) p.2), Equiv.apply_symm_apply]
  simp [site, splitAt, and_comm]

theorem weight_shift [NeZero n] (v : Fin n → Bool) (i : Fin n) :
    weight (shift v i) = weight v :=
  Equiv.sum_comp (Equiv.addLeft i) (fun k => (v k).toNat)

private theorem recover_bit (j : Fin n) (u v : Fin n → Bool)
    (hw : weight u = weight v) (hk : ∀ k, k ≠ j → u k = v k) : u j = v j := by
  unfold weight at hw
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add Finset.univ (fun k => (v k).toNat) (Finset.mem_univ j)] at hw
  have hs : ∑ k ∈ Finset.univ.erase j, (u k).toNat =
      ∑ k ∈ Finset.univ.erase j, (v k).toNat :=
    Finset.sum_congr rfl fun k h => congrArg Bool.toNat (hk k (Finset.mem_erase.mp h).1)
  rw [hs] at hw
  exact (by decide : ∀ a b : Bool, a.toNat = b.toNat → a = b) _ _ (Nat.add_left_cancel hw)

private theorem lost_ones [NeZero n] (w : Bool → Fin n → Bool) (j : Fin n) (a : Bool) :
    Fintype.card {i // (site w j).lost (a, i) = true} = weight (w a) := by
  rw [Fintype.card_subtype, ← Nat.cast_id (Finset.card _), ← Finset.sum_boole]
  apply Fintype.sum_equiv (Equiv.addRight j)
  intro i
  change (if w a (i + j) = true then 1 else 0) = (w a (i + j)).toNat
  cases w a (i + j) <;> rfl

namespace Necklace

variable (h : Necklace w)

include h in
theorem weight_eq (a b : Bool) : weight (w a) = weight (w b) := by
  cases a <;> cases b <;> first | rfl | exact h.balanced | exact h.balanced.symm

include h in
theorem correctable [NeZero n] (j : Fin n) : (site w j).Correctable where
  unique := by
    intro p q hpq
    apply h.separated
    have hk : ∀ k, k ≠ j → shift (w p.1) p.2 k = shift (w q.1) q.2 k :=
      fun k hne => congrFun hpq ⟨k, hne⟩
    funext k
    by_cases he : k = j
    · subst k
      exact recover_bit j _ _ (by rw [weight_shift, weight_shift, h.weight_eq p.1 q.1]) hk
    · exact hk k he
  counts := by
    intro a b e
    have h1 := (lost_ones w j a).trans ((h.weight_eq a b).trans (lost_ones w j b).symm)
    cases e
    · simp only [← Bool.not_eq_true, Fintype.card_subtype_compl, h1]
    · exact h1


include h in
/-- The complete physical words are orthonormal before any choice of erasure. -/
theorem cyclic_orthonormal [NeZero n] (b c : Bool) :
    overlap (cyclic w (ket b)) (cyclic w (ket c)) = if b = c then 1 else 0 := by
  have he := (h.correctable 0).encode_isometry false (ket b) (ket c)
  rw [overlap_ket] at he
  refine Eq.trans ?_ he
  unfold overlap
  rw [← Equiv.sum_comp (splitAt (0 : Fin n)).symm, Fintype.sum_prod_type]
  simp_rw [encode_eq_cyclic]

end Necklace

open Patch.Correctable

/-- Each erased bit in the six-register code is maximally mixed. -/
theorem six_knill_laflamme (j : Fin 6) (x y : Bool → ℂ) (e d : Bool) :
    overlap ((site six j).encode x e) ((site six j).encode y d) =
      overlap x y * (if e = d then 1 / 2 else 0) := by
  rw [(six_necklace.correctable j).knill_laflamme false]
  congr 1
  by_cases hed : e = d
  · subst d
    rw [ite_eq_left rfl]
    have hc : Fintype.card {i // (site six j).lost (false, i) = e} = 3 := by
      cases e
      · simp only [← Bool.not_eq_true, Fintype.card_subtype_compl, lost_ones, Fintype.card_fin]
        decide
      · rw [lost_ones]
        decide
    have hu := uniform_normalized (Fin 6)
    rw [Fintype.card_fin] at hu
    unfold overlap
    calc
      _ = ∑ i : Fin 6, if (site six j).lost (false, i) = e then
          conj (uniform (Fin 6)) * uniform (Fin 6) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : (site six j).lost (false, i) = e <;> simp [ancilla, hi]
      _ = _ := by
        rw [← Finset.sum_filter, Finset.sum_const, ← Fintype.card_subtype, hc, nsmul_eq_mul]
        norm_num at hu ⊢
        linear_combination hu / 2
  · rw [ite_eq_right hed]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : (site six j).lost (false, i) = e
    · simp [ancilla, hi, hed]
    · simp [ancilla, hi]

/-- Discard any one known site, coherently decode the remaining five bits, and
trace out the aligned sample. Every entry of the logical outer product is restored. -/
theorem six_recover (j : Fin 6) (x y : Bool → ℂ) (b c : Bool) :
    (six_necklace.correctable j).decode false
      (erase ((site six j).encode x) ((site six j).encode y)) b c = x b * conj (y c) :=
  (six_necklace.correctable j).recover false x y b c

end TDCSG.Physics.Code
