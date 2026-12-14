/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ActionReadoutDiagonal
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# A complete transversal of the erased square action

Separate the planar lift and the diagonal phase at the input.
The lift chosen for each permutation need not be multiplicative.
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift

namespace TDCSG.Physics.ActionReadout.Square

variable (B : Erasure)

theorem erased_le : B.group ≤ diagonal := fun d h ↦
  ⟨B.word ⟨d, h⟩, B.fixed ⟨d, h⟩, B.counter ⟨d, h⟩⟩

/-- Erased diagonals, viewed inside the subgroup of all diagonal words. -/
def hidden : AddSubgroup diagonal := B.group.comap diagonal.subtype

/-- The surviving input phases. -/
abbrev Residual := diagonal ⧸ hidden B

/-- A complete action label. -/
abbrev Label := Planar × Residual B

theorem card_hidden : Nat.card (hidden B) = Nat.card B.group :=
  Nat.card_congr
    { toFun := fun d ↦ ⟨d.val.val, d.property⟩
      invFun := fun d ↦ ⟨⟨d.val, erased_le B d.property⟩, d.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

theorem card_labels : Nat.card (Label B) * Nat.card B.group = 122880 := by
  have h := (hidden B).card_eq_card_quotient_mul_card_addSubgroup
  rw [card_hidden] at h
  rw [Nat.card_prod, mul_assoc, ← h, card_diagonal, Nat.card_eq_fintype_card, card_planar]
  rfl

theorem card_projective : Nat.card (Label projective) = 61440 := by
  have h := card_labels projective
  change _ * Nat.card scalars = _ at h
  rw [card_scalars] at h
  omega

theorem card_residual : Nat.card (Residual projective) = 512 := by
  have h := card_projective
  rw [Nat.card_prod, Nat.card_eq_fintype_card, card_planar] at h
  omega

/-- One signed word for each quotient label. -/
def representative (g : Label B) := loop g.2.out ++ lift g.1

theorem representative_perm (g : Label B) : perm (representative B g) = perm (lift g.1) :=
  Equiv.ext fun i ↦ (dest_append _ _ i).trans (congrArg (dest _) (loop_dest _ _))

theorem representative_ticks (g : Label B) :
    ticks (representative B g) = g.2.out.val + ticks (lift g.1) := by
  funext i
  rw [representative, ticks_append, loop_dest, loop_ticks]
  rfl

theorem representative_distinct (g f : Label B) :
    Same B (representative B g) (representative B f) → g = f := by
  rcases g with ⟨p, r⟩
  rcases f with ⟨q, t⟩
  rintro ⟨he, hd⟩
  rw [representative_perm, representative_perm, ← label_eq_iff, label_lift, label_lift] at he
  change p = q at he
  subst q
  rw [representative_ticks, representative_ticks, add_sub_add_right_eq_sub] at hd
  have hr : (r.out : Residual B) = (t.out : Residual B) :=
    QuotientAddGroup.eq_iff_sub_mem.mpr hd
  exact Prod.ext rfl (r.out_eq.symm.trans (hr.trans t.out_eq))

theorem representative_covers (u : Word) : ∃ g, Same B u (representative B g) := by
  let p := label u
  have he : perm u = perm (lift p) := (label_eq_iff _ _).mp (label_lift p).symm
  let d : diagonal := ⟨_, ((same_planar _ _).mpr he).2⟩
  let r : Residual B := d
  refine ⟨(p, r), he.trans (representative_perm B (p, r)).symm, ?_⟩
  rw [representative_ticks, add_comm, sub_add_eq_sub_sub]
  have hd : d - r.out ∈ hidden B := QuotientAddGroup.eq_iff_sub_mem.mp r.out_eq.symm
  exact hd

variable {B} {I : Type*} {k : ℕ}

/-- After the lossless restriction to one character, exact readout is equivalent
to orthonormality on the chosen transversal. -/
theorem Pure.readout_iff {J : I → Space (Slots k)} {x : Slots k} (hp : Pure B J x) :
    Readout B J ↔
      Joint (fun z : Label B × I ↦ act k (representative B z.1) (J z.2)) :=
  ⟨fun h ↦ h.joint _ (representative_distinct B),
    hp.readout _ (representative_covers B)⟩

/-- The scalar restriction holds on every fixed-length space. -/
theorem pure_projective (J : I → Space (Slots k)) (x : Slots k) : Pure projective J x := by
  intro i y _ b
  exact Finset.prod_congr rfl fun j _ ↦ congrArg root (b.property.2 (y j) (x j))

end TDCSG.Physics.ActionReadout.Square
