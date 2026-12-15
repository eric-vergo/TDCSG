/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.HingeFramesBasic
public import TDCSG.Physics.HingePosition
public import TDCSG.Physics.HingeFramesObstruction
import Mathlib.Data.Fintype.Powerset

/-! # Full spin lifts over a registered hinge permutation -/

@[expose] public section

open Equiv TDCSG.Family

namespace TDCSG.Physics.HingeSpin.Register

open SpinMask

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : ℕ} {R : ℝ}
variable (P : Register ι N M R)

/-- Apply a word on each full registered spin fibre. -/
def restriction (w : Word) : ι → SpinFiber → SpinBundle :=
  fun i v ↦ (eval N M R w).2 (P.site i, v)

/-- The second word differs from the reference word by the specified input signs. -/
def relativeSign (u w : Word) (S : Finset ι) : Prop :=
  ∀ i (v : SpinFiber), P.restriction u i v =
    P.restriction w i (if i ∈ S then -v else v)

/-- A word's full spin restriction distinguishes every pair of input masks. -/
theorem mask_unique {S T : Finset ι} {w : Word}
    (h : ∀ i (v : SpinFiber), P.restriction w i (if i ∈ S then -v else v) =
      P.restriction w i (if i ∈ T then -v else v)) : S = T := by
  ext i
  have heq := (eval N M R w).2.injective (h i (![1, 0] : SpinFiber))
  have hc := congrArg (fun v : SpinBundle ↦ v.2 0) heq
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
    first | (norm_num [hs, ht] at hc; done) | simp [hs, ht]

/-- Any two actual words agreeing on the position of every register label differ by a
unique input mask on the full spin fibres. Its support is even at two even orders. -/
theorem relativeSign_existsUnique {u w : Word}
    (h : ∀ i, (eval N M R u).1 (P.site i) = (eval N M R w).1 (P.site i)) :
    ∃! S : Finset ι, P.relativeSign u w S ∧ (Odd N ∨ Odd M ∨ Even S.card) := by
  have hfix (i : ι) : (eval N M R (undo w ++ u)).1 (P.site i) = P.site i := by
    rw [eval_append, eval_undo, Prod.fst_mul, Perm.mul_apply, h, Prod.fst_inv,
      Perm.inv_def, Equiv.symm_apply_apply]
  obtain ⟨S, hS⟩ := exists_signs_of_field P.site P.injective P.turn P.squaredFrame
    P.squaredFrame_ne_zero P.step P.squaredFrame_turn (undo w ++ u) hfix
  have hrel : P.relativeSign u w S := by
    intro i v
    apply (eval N M R w).2.symm.injective
    simpa only [restriction, eval_append, eval_undo, Prod.snd_mul, Prod.snd_inv,
      Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply] using hS i v
  refine ⟨S, ⟨hrel, (relative_masks P w S).mp ⟨u, hrel⟩⟩, ?_⟩
  intro T hT
  exact mask_unique P fun i v ↦ (hT.1 i v).symm.trans (hrel i v)

/-- Realized restrictions of actual words with the prescribed positional permutation. -/
def RegisteredLifts (p : Perm ι) :=
  {f : ι → SpinFiber → SpinBundle // ∃ w : Word, P.restriction w = f ∧
    ∀ i, (eval N M R w).1 (P.site i) = P.site (p i)}

/-- A permitted mask realized before a reference word preserves its registered permutation. -/
theorem masked_mem_registeredLifts {p : Perm ι} {w : Word}
    (hw : ∀ i, (eval N M R w).1 (P.site i) = P.site (p i))
    (S : {S : Finset ι // Odd N ∨ Odd M ∨ Even S.card}) :
    ∃ u : Word,
      P.restriction u = (fun i v ↦ P.restriction w i (if i ∈ S.1 then -v else v)) ∧
      ∀ i, (eval N M R u).1 (P.site i) = P.site (p i) := by
  obtain ⟨u, hu⟩ := (relative_masks P w S.1).mpr S.2
  refine ⟨u, funext (fun i ↦ funext (hu i)), fun i ↦ ?_⟩
  simpa only [eval_fst, hw] using congrArg Prod.fst (hu i 0)

/-- A reference word identifies the distinct spin lifts of its registered permutation
with all masks at an odd order, or with the even masks at two even orders. -/
def liftEquiv {p : Perm ι} (w : Word)
    (hw : ∀ i, (eval N M R w).1 (P.site i) = P.site (p i)) :
    {S : Finset ι // Odd N ∨ Odd M ∨ Even S.card} ≃ P.RegisteredLifts p := by
  let act (S : {S : Finset ι // Odd N ∨ Odd M ∨ Even S.card}) : P.RegisteredLifts p :=
    ⟨fun i v ↦ P.restriction w i (if i ∈ S.1 then -v else v),
      masked_mem_registeredLifts P hw S⟩
  refine Equiv.ofBijective act ⟨?_, ?_⟩
  · intro S T h
    apply Subtype.ext
    exact mask_unique P fun i v ↦ congrFun (congrFun (congrArg Subtype.val h) i) v
  · rintro ⟨f, u, rfl, hu⟩
    obtain ⟨S, ⟨hs, hparity⟩, _⟩ := P.relativeSign_existsUnique fun i ↦ (hu i).trans (hw i).symm
    exact ⟨⟨S, hparity⟩, Subtype.ext (funext fun i ↦ funext fun v ↦ (hs i v).symm)⟩

/-- Every attainable site permutation has a fibre of lifts in bijection
with the permitted sign masks. -/
def liftEquivOfMem {p : Perm ι} (hp : p ∈ P.positionGroup) :
    {S : Finset ι // Odd N ∨ Odd M ∨ Even S.card} ≃ P.RegisteredLifts p :=
  P.liftEquiv (Classical.choose hp) (Classical.choose_spec hp)

omit [DecidableEq ι] in
private theorem card_even_masks (j : ι) :
    Fintype.card {S : Finset ι // Even S.card} = 2 ^ (Fintype.card ι - 1) := by
  classical
  let toggle (S : Finset ι) : Finset ι := if j ∈ S then S.erase j else insert j S
  have htoggle : Function.Involutive toggle := by
    intro S
    by_cases h : j ∈ S
    · simp [toggle, h, Finset.insert_erase h]
    · simp [toggle, h, Finset.erase_insert h]
  have hpar (S : Finset ι) : Even (toggle S).card ↔ ¬ Even S.card := by
    change Even (if j ∈ S then S.erase j else insert j S).card ↔ _
    by_cases h : j ∈ S
    · rw [ite_eq_left h, ← Finset.card_erase_add_one h, Nat.even_add_one, not_not]
    · rw [ite_eq_right h, Finset.card_insert_of_notMem h, Nat.even_add_one]
  let e : {S : Finset ι // Even S.card} ≃ {S : Finset ι // ¬ Even S.card} :=
    { toFun := fun S ↦ ⟨toggle S.1, fun h ↦ (hpar S.1).mp h S.2⟩
      invFun := fun S ↦ ⟨toggle S.1, (hpar S.1).mpr S.2⟩
      left_inv := fun S ↦ Subtype.ext (htoggle S.1)
      right_inv := fun S ↦ Subtype.ext (htoggle S.1) }
  have h := Fintype.card_congr e
  rw [Fintype.card_subtype_compl, Fintype.card_finset] at h
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
  rw [← Nat.sub_add_cancel hn, pow_succ] at h
  change _ = 2 ^ (Fintype.card ι - 1) * 2 - _ at h
  omega

omit [DecidableEq ι] in
/-- The number of distinct restrictions over any attainable position permutation is
two to the number of sites, halved when both orders are even. -/
theorem card_registeredLifts {p : Perm ι} (hp : p ∈ P.positionGroup) :
    Nat.card (P.RegisteredLifts p) =
      if Odd N ∨ Odd M then 2 ^ Fintype.card ι else 2 ^ (Fintype.card ι - 1) := by
  classical
  rw [← Nat.card_congr (P.liftEquivOfMem hp)]
  split_ifs with h
  · rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ : Finset ι ↦ h.elim Or.inl (Or.inr ∘ Or.inl)),
      Nat.card_eq_fintype_card, Fintype.card_finset]
  · have e : {S : Finset ι // Odd N ∨ Odd M ∨ Even S.card} ≃ {S : Finset ι // Even S.card} :=
      Equiv.subtypeEquivRight fun S ↦
        ⟨fun hS ↦ hS.elim (fun hn ↦ (h (Or.inl hn)).elim)
          (fun hS' ↦ hS'.elim (fun hm ↦ (h (Or.inr hm)).elim) id),
          Or.inr ∘ Or.inr⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, card_even_masks P.joint]

end
end TDCSG.Physics.HingeSpin.Register
end
