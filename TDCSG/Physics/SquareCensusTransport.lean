/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareCensusMarker

/-!
# Signed transport with a reference of arbitrary length

A lift is weighted by the inverse gain on the preimage of the reference
and the sign of its permutation. The normalization cancels any change of
spelling in every matching coordinate.
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift Finset
open TDCSG.Physics.ActionReadout.Square.Nine (perm_append perm_undo transport transport_perm)

namespace TDCSG.Physics.ActionReadout.Square.Census

variable {t k : ℕ} {z : Slots t} {B : Erasure} {x y : Slots k} {ψ : Frequency B}

/-- Preimage of the entire reference string. -/
def source (z : Slots t) (u : Word) := (perm u).symm ∘ z

theorem source_append (u w : Word) (hw : perm w ∘ z = z) : source z (u ++ w) = source z u := by
  funext i
  have h : (perm w).symm (z i) = z i := (perm w).symm_apply_eq.mpr (congrFun hw i).symm
  rw [source, source, perm_append]
  exact congrArg (perm u).symm h

theorem gain_append (u v : Word) (x : Slots k) :
    gain (u ++ v) x = gain u x * gain v (perm u ∘ x) := by
  simp only [gain, ticks_append, root_add, Finset.prod_mul_distrib]
  rfl

/-- Normalize the lift in the common diagonal character. -/
def weight (z : Slots t) (u : Word) : ℂ :=
  ((Equiv.Perm.sign (perm u)).val : ℂ) / gain u (source z u)

theorem weight_ne (z : Slots t) (u : Word) : weight z u ≠ 0 :=
  div_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _))
    (norm_ne_zero_iff.mp (by simp))

theorem source_fixed (w : Word) (hw : perm w ∘ z = z) : source z w = z :=
  funext fun i ↦ (perm w).symm_apply_eq.mpr (congrFun hw i).symm

theorem target (z : Slots t) (u : Word) : perm u ∘ source z u = z := by
  funext i
  simp [source]

private theorem weight_append (u w : Word) (hw : perm w ∘ z = z) :
    weight z (u ++ w) = weight z w * weight z u := by
  unfold weight
  rw [source_append _ _ hw, gain_append, target, source_fixed _ hw,
    perm_append, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, div_mul_div_comm,
    mul_comm (gain u _)]

private theorem comparison {u v : Word} (h : perm u = perm v) :
    ∃ d : diagonal, ∀ {n : ℕ} (a : Slots n),
      gain v a = gain u a * character (perm u ∘ a) d := by
  let w := undo u ++ v
  have hp : perm w = 1 := by rw [show w = _ by rfl, perm_append, perm_undo, h, mul_inv_cancel]
  let d : diagonal := ⟨ticks w, w, fun i ↦ DFunLike.congr_fun hp i, rfl⟩
  refine ⟨d, fun {_} a ↦ ?_⟩
  have he : ticks (u ++ w) = ticks v := by
    funext i
    dsimp [w]
    rw [ticks_append, ticks_append, dest_undo, ← add_assoc, ticks_undo, zero_add]
  change _ = gain u a * gain w (perm u ∘ a)
  rw [← gain_append]
  simp only [gain, he]

theorem weight_action {u v : Word} (h : perm u = perm v) (hy : Matches y z)
    (a : Space (Slots k)) : weight z u * act k u a y = weight z v * act k v a y := by
  obtain ⟨d, hd⟩ := comparison h
  let r := source y u
  have hr : perm u ∘ r = y := target _ _
  have hv : perm v ∘ r = y := by rw [← h, hr]
  have hs : source z v = source z u := by rw [source, source, h]
  have ht : act k v a y = act k u a y * character z d := by
    have e := act_at v a r
    rw [hv, hd, hr, hy d, ← mul_assoc, ← act_at, hr] at e
    exact e
  have hn : character z d ≠ 0 := norm_ne_zero_iff.mp (by simp)
  rw [ht, weight, weight, hs, hd, target, h]
  field_simp

theorem transport_source (w : Word) (hw : perm w ∘ z = z) (p : Planar) :
    source z (lift (transport w p)) = source z (lift p) := by
  unfold source
  rw [transport_perm]
  exact source_append _ _ hw

theorem transport_value (w : Word) (hw : perm w ∘ z = z) (p : Planar)
    (hy : Matches y z) (a : Space (Slots k)) :
    weight z (lift (transport w p)) * act k (lift (transport w p)) a (perm w ∘ y) =
      (weight z w * gain w y) * (weight z (lift p) * act k (lift p) a y) := by
  rw [weight_action (transport_perm w p) (hy.move w hw),
    act_append, act_at, weight_append _ _ hw]
  ac_rfl

/-- Permutations preserving the reference preserve the restricted character. -/
theorem Marker.transport_mem (hz : Marker B x ψ z) (w : Word) (hw : perm w ∘ z = z)
    (p : Planar) (hp : p ∈ stabilizer B x) : transport w p ∈ stabilizer B x := by
  classical
  refine mem_filter.mpr ⟨mem_univ _, fun b ↦ ?_⟩
  have he : character x (b.val ∘ perm w) = character x b.val := by
    rw [← hz.restrict ⟨_, B.normal w _ b.property⟩, ← hz.restrict b]
    change character (perm w ∘ z) b.val = character z b.val
    rw [hw]
  rw [transport_perm, perm_append]
  exact ((mem_filter.mp hp).2 ⟨_, B.normal w _ b.property⟩).trans he

end TDCSG.Physics.ActionReadout.Square.Census
